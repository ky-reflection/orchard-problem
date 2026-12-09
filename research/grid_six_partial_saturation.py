"""Test order constraints involving five proposed saturated cells simultaneously."""

import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from csv import DictReader
import gzip
from itertools import combinations
import json
from pathlib import Path
from time import monotonic

import z3

from grid_direction_symmetry import axis_matchings, read_matching
from grid_global import pivot_matchings
from grid_orbit_search import automorphisms, tasks_for
from grid_real import cells_for
from grid_six_chart_support import supported_pencils
from grid_six_linear_order import grid_constraints, triple_constraints
from grid_six_order_sat import coordinate_labels
from grid_six_projected_order import ProjectedOrder


def canonical_sets(cycles, mates, labels, pivot):
    group = [g for g in automorphisms((*axis_matchings(cycles), mates)) if pivot is None or g[pivot] == pivot]
    for points in combinations((p for p, mate in enumerate(mates) if mate >= 0), 5):
        if pivot is not None and pivot not in points:
            continue
        if any(len({labels[p][axis] for p in points}) < 5 for axis in (0, 1)):
            continue
        if all(points <= tuple(sorted(g[p] for p in points)) for g in group):
            yield points


def build(cycles, mates, pivot, timeout, exact_pivot, alternate=False, midpoints=False, masks=False,
          projected=False, mode="partial", choices=None, target=42, linear_determinants=False,
          exact_points=None, canonical_support=None, degree_cuts=False, ordinary_degree_cap=None,
          coordinates_out=None):
    singles = mates.count(-1)
    if (target == 42 and singles != 2) or (target == 41 and (singles not in (0, 2) or mode != "complete")):
        raise ValueError("Unsupported target or diagonal pattern")
    if pivot is not None and mates[pivot] < 0:
        raise ValueError("An anchored search requires a paired pivot")
    exact = exact_points is not None
    if exact:
        solver = z3.Then("simplify", "card2bv", "bit-blast", "simplify", "qfnra-nlsat").solver()
    else:
        solver = z3.SolverFor("QF_NRA" if exact_pivot else "QF_LRA")
    solver.set(timeout=timeout)
    if projected:
        paired = [a for a, mate in enumerate(mates) if mate >= 0]
        order = ProjectedOrder(solver, cycles, mates, paired[-1] if alternate else paired[0],
                               linear_determinants)
        points = order.points
    else:
        order = None
        points = grid_constraints(solver, cycles, mates, alternate)
    if coordinates_out is not None:
        coordinates_out.extend(points)
    if exact:
        exact_points.extend((x, y, z3.RealVal(1)) for x, y, _ in points)
        exact_points.extend(tuple(map(z3.RealVal, p)) for p in ((1, 0, 0), (0, 1, 0), (1, 1, 0)))
    labels = coordinate_labels(cycles, mates)
    saturated = [z3.Bool(f"s{i}") for i in range(14)]
    complete = mode == "complete"
    if target == 41:
        solver.add(z3.AtLeast(*saturated, 2 if singles else 1))
        solver.add(z3.AtMost(*saturated, 6 if singles else 7))
    elif complete:
        solver.add(z3.AtLeast(*saturated, 5), z3.AtMost(*saturated, 6))
    else:
        solver.add(z3.PbEq([(s, 1) for s in saturated], 5))
    if pivot is not None:
        solver.add(saturated[pivot])
    if masks:
        solver.add(z3.Or(*(z3.And(*(saturated[p] for p in group))
                           for group in canonical_sets(cycles, mates, labels, pivot))))
    for a, mate in enumerate(mates):
        if mate < 0:
            solver.add(z3.Not(saturated[a]))
    uncovered = set()
    for a, b in combinations(range(14), 2):
        x, y, d = labels[a]
        xx, yy, dd = labels[b]
        if x == xx or y == yy:
            if singles:
                solver.add(z3.Or(z3.Not(saturated[a]), z3.Not(saturated[b])))
        elif d != dd:
            uncovered.add((a, b))

    cover = defaultdict(list)
    lines = []
    for triple in combinations(range(14), 3):
        pairs = tuple(combinations(triple, 2))
        if any(pair not in uncovered for pair in pairs):
            continue
        a, b, c = triple
        chosen = z3.Bool(f"p{a}_{b}_{c}")
        if choices is not None:
            choices[triple] = chosen
        lines.append(chosen)
        conditions = [] if exact else (triple_constraints(points, triple, midpoints) if order is None
                                       else order.constraints(triple, midpoints))
        if exact or (exact_pivot and pivot in triple):
            ax, ay, _ = points[a]
            bx, by, _ = points[b]
            cx, cy, _ = points[c]
            collinear = (bx - ax) * (cy - ay) == (cx - ax) * (by - ay)
            if exact:
                solver.add(chosen == collinear)
            else:
                conditions.append(collinear)
        status = [saturated[i] for i in triple]
        if singles:
            conditions.append(z3.Not(z3.And(*status)))
        solver.add(z3.Implies(chosen, z3.And(*conditions)))
        if not complete:
            solver.add(z3.Implies(chosen, z3.Or(*status)))
        for pair in pairs:
            cover[pair].append(chosen)
    ordinary = defaultdict(list)
    ordinary_edges = []
    for a, b in sorted(uncovered):
        alternatives = cover[a, b]
        if complete:
            edge = z3.Bool(f"ordinary{a}_{b}")
            ordinary[a].append(edge)
            ordinary[b].append(edge)
            ordinary_edges.append(edge)
            solver.add(z3.PbEq([(choice, 1) for choice in [*alternatives, edge]], 1))
        else:
            if len(alternatives) > 1:
                solver.add(z3.AtMost(*alternatives, 1))
            solver.add(z3.Implies(z3.Or(saturated[a], saturated[b]), z3.Or(*alternatives)))
    if target == 41:
        solver.add(z3.PbEq([(edge, 1) for edge in ordinary_edges], 13 - singles))
        degrees = []
        for a, mate in enumerate(mates):
            degree = [(edge, 1) for edge in ordinary[a]]
            at_infinity = int(mate < 0)
            solver.add(z3.Implies(saturated[a], z3.PbEq(degree, 0)))
            # Each ordinary neighbor has degree at least two. A vertex of
            # degree d therefore contributes at least 3d to the degree sum 26.
            maximum = min(ordinary_degree_cap or 8, len(degree) + at_infinity)
            positive = {d: z3.PbEq(degree, d - at_infinity) for d in range(2, maximum + 1, 2)}
            degrees.append(positive)
            solver.add(z3.Implies(z3.Not(saturated[a]), z3.Or(*positive.values())))
        if degree_cuts:
            high = [(test, degree // 2 - 1) for options in degrees for degree, test in options.items()
                    if degree > 2]
            solver.add(z3.PbEq(high + [(z3.Not(s), 1) for s in saturated], 13 - singles // 2))
            # Deleting two points leaves 26 plus half the size of their
            # ordinary cut. The 15-point bound 31 limits that cut to ten.
            for a, b in combinations(range(14), 2):
                for d, p in degrees[a].items():
                    for e, q in degrees[b].items():
                        if d + e <= 10:
                            continue
                        if d + e == 12 and (a, b) in uncovered:
                            ordinary_pair = z3.Bool(f"ordinary{a}_{b}")
                            solver.add(z3.Implies(z3.And(p, q), ordinary_pair))
                        else:
                            solver.add(z3.Or(z3.Not(p), z3.Not(q)))
        if canonical_support is not None:
            for point, mate, total, matchings in supported_pencils(cycles, mates):
                allowed = [z3.And(*(choices[tuple(sorted((point, a, b)))] for a, b in matching))
                           for matching in matchings]
                degree_two = degrees[mate].get(2, z3.BoolVal(False))
                solver.add(z3.Implies(z3.And(saturated[point], degree_two), z3.Or(*allowed)))
                canonical_support.append((point, mate, total, len(matchings)))
    elif complete:
        solver.add(z3.PbEq([(edge, 1) for edge in ordinary_edges], 8))
        high = [z3.Bool(f"high{a}") for a in range(14)]
        solver.add(z3.AtMost(*high, 1))
        for a, mate in enumerate(mates):
            degree = [(edge, 1) for edge in ordinary[a]]
            at_infinity = int(mate < 0)
            solver.add(z3.Implies(saturated[a], z3.And(z3.Not(high[a]), z3.PbEq(degree, 0))))
            solver.add(z3.Implies(high[a], z3.PbEq(degree, 4 - at_infinity)))
            solver.add(z3.Implies(z3.And(z3.Not(high[a]), z3.Not(saturated[a])), z3.PbEq(degree, 2 - at_infinity)))
    elif mode == "balanced":
        empty = [z3.Not(z3.And(saturated[a], saturated[b])) for a, b in enumerate(mates) if a < b]
        solver.add(z3.PbEq([(term, 1) for term in [*lines, *empty]], 21))
    return solver


def canonical_incidence(solver, cycles, mates, choices):
    saturated = [z3.Bool(f"s{i}") for i in range(14)]
    prefix = sorted(choices)[:32]
    for permutation in automorphisms((*axis_matchings(cycles), mates)):
        if all(i == j for i, j in enumerate(permutation)):
            continue
        comparisons = list(zip(saturated, (saturated[i] for i in permutation)))
        comparisons.extend((choices[t], choices[tuple(sorted(permutation[i] for i in t))])
                           for t in prefix)
        suffix = z3.BoolVal(True)
        for a, b in reversed(comparisons):
            if not a.eq(b):
                suffix = z3.Or(z3.And(a, z3.Not(b)), z3.And(a == b, suffix))
        solver.add(suffix)


def test(task, timeout, exact_pivot, alternate, midpoints, masks, projected, mode, split_saturation=False, target=42,
         linear_determinants=False, exact=False, projective_cuts=(), incidence_symmetry=False,
         pivot_restrictions=(), canonical_support=False, degree_cuts=False):
    start = monotonic()
    pivot = task["pivot"]
    points = [] if exact else None
    choices = {} if projective_cuts or incidence_symmetry or pivot_restrictions or canonical_support else None
    support_counts = [] if canonical_support else None
    solver = build(task["cycles"], task["mates"], pivot, timeout, exact_pivot, alternate, midpoints, masks,
                   projected, mode, choices=choices, target=target, linear_determinants=linear_determinants,
                   exact_points=points, canonical_support=support_counts, degree_cuts=degree_cuts)
    for premises, conclusion in projective_cuts:
        clause = [z3.Not(choices[premise]) for premise in premises]
        if conclusion:
            clause.append(choices[conclusion])
        solver.add(z3.Or(*clause))
    if incidence_symmetry:
        canonical_incidence(solver, task["cycles"], task["mates"], choices)
    for point, matchings in pivot_restrictions:
        alternatives = [z3.And(*(choices[tuple(sorted((point, a, b)))] for a, b in matching))
                        for matching in matchings]
        solver.add(z3.Implies(z3.Bool(f"s{point}"), z3.Or(*alternatives)))
    row = {"orbit": task["orbit"], "pivot": pivot, "points": task["points"], "mode": mode, "target": target}
    if linear_determinants:
        row["linear_determinants"] = True
    if exact:
        row["exact"] = True
    if projective_cuts:
        row["projective_cuts"] = len(projective_cuts)
    if incidence_symmetry:
        row["incidence_symmetry"] = True
    if pivot_restrictions:
        row["remaining_pivot_matchings"] = {p: len(m) for p, m in pivot_restrictions}
    if canonical_support:
        row["canonical_support"] = [sum(r[2] for r in support_counts), sum(r[3] for r in support_counts)]
    if degree_cuts:
        row["degree_cuts"] = True
    if split_saturation:
        if target == 42:
            sizes = (5, 6)
        elif -1 in task["mates"]:
            sizes = range(2, 7)
        else:
            sizes = range(1, 8)
        counts = []
        for s in sizes:
            solver.push()
            solver.add(z3.PbEq([(z3.Bool(f"s{i}"), 1) for i in range(14)], s))
            counts.append(solver.check())
            solver.pop()
        row["saturation_cases"] = {s: str(status) for s, status in zip(sizes, counts)}
        status = z3.sat if z3.sat in counts else z3.unsat if all(v == z3.unsat for v in counts) else z3.unknown
    else:
        status = solver.check()
        if status == z3.unknown:
            row["reason"] = solver.reason_unknown()
    if exact and status == z3.sat:
        model = solver.model()
        coordinates = [tuple(model.eval(value, model_completion=True) for value in point) for point in points]
        covered = set()
        total = 0
        for triple in combinations(range(len(coordinates)), 3):
            (x, y, z), (a, b, c), (d, e, f) = (coordinates[i] for i in triple)
            determinant = z3.simplify(x * (b * f - c * e) - y * (a * f - c * d) + z * (a * e - b * d))
            collinear = z3.simplify(determinant == 0)
            if z3.is_true(collinear):
                pairs = set(combinations(triple, 2))
                if pairs & covered:
                    raise ValueError("The proposed realization has four collinear points")
                covered.update(pairs)
                total += 1
            elif not z3.is_false(collinear):
                raise ValueError("Unable to compare a witness determinant with zero")
        if total != target:
            raise ValueError(f"The proposed realization has {total} three-point lines")
        row["coordinates"] = [[value.sexpr() for value in point] for point in coordinates]
    row.update(status=str(status), seconds=round(monotonic() - start, 4))
    return row


def read_projective_cuts(path):
    def triple(value):
        return tuple(map(int, value.split("-"))) if value else None

    cuts = defaultdict(list)
    if path is not None:
        with path.open() as stream:
            for row in DictReader(stream):
                premises = tuple(triple(item) for item in row["premises"].split("|") if item)
                cuts[int(row["orbit"])].append((premises, triple(row["conclusion"])))
    return cuts


def pivot_restrictions_for(path, tasks, target):
    if path is None:
        return {}
    by_orbit = {task["orbit"]: task for task in tasks}
    saved = defaultdict(lambda: defaultdict(set))
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt") as stream:
        for row in map(json.loads, stream):
            if row["orbit"] not in by_orbit:
                continue
            if row.get("strict_upper_threshold", target + 1) <= target or (
                row["complete"] and (row["max_three_point_lines"] or 0) < target
            ):
                saved[row["orbit"]][row["pivot"]].add(tuple(map(tuple, row["matching"])))
    restrictions = {}
    for orbit, branches in saved.items():
        task = by_orbit[orbit]
        cycles, mates = task["cycles"], task["mates"]
        cells = cells_for(cycles)
        group = tuple(automorphisms((*axis_matchings(cycles), mates)))
        excluded = defaultdict(set)
        for pivot, matchings in branches.items():
            indexed = set(pivot_matchings(cells, pivot, mates))
            if mates[pivot] < 0 or not matchings <= indexed:
                raise ValueError(f"Archive does not match the pivot enumeration for class {orbit}")
            for permutation in group:
                excluded[permutation[pivot]].update(
                    tuple(sorted(tuple(sorted((permutation[a], permutation[b]))) for a, b in matching))
                    for matching in matchings
                )
        restrictions[orbit] = [
            (pivot, sorted(set(pivot_matchings(cells, pivot, mates)) - ruled_out))
            for pivot, ruled_out in sorted(excluded.items())
        ]
    return restrictions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbits", type=Path)
    parser.add_argument("--orbit", type=int, action="append")
    parser.add_argument("--selection-file", type=Path, help="one orbit index per line")
    parser.add_argument("--timeout", type=int, default=12000)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--exact-pivot", action="store_true")
    parser.add_argument("--whole-orbit", action="store_true")
    parser.add_argument("--alternate-normalization", action="store_true")
    parser.add_argument("--midpoints", action="store_true")
    parser.add_argument("--projective-cuts", type=Path, help="use the cuts from grid_incidence --cuts")
    parser.add_argument("--incidence-symmetry", action="store_true")
    parser.add_argument("--pivot-certificates", type=Path, help="reuse certified branches from the orbit table")
    parser.add_argument("--canonical-support", action="store_true",
                        help="keep charts of the preferred six-diagonal support")
    parser.add_argument("--degree-cuts", action="store_true",
                        help="include the ordinary-degree sum and the 15-point deletion bound")
    parser.add_argument("--canonical-masks", action="store_true")
    parser.add_argument("--projected-coordinates", action="store_true")
    parser.add_argument("--linear-determinants", action="store_true")
    parser.add_argument("--exact", action="store_true", help="require and check every actual determinant")
    parser.add_argument("--mode", choices=("partial", "balanced", "complete"), default="partial")
    parser.add_argument("--target", type=int, choices=(41, 42), default=42)
    parser.add_argument("--split-saturation", action="store_true", help="check the two saturation counts separately")
    args = parser.parse_args()
    selected = set(args.orbit or ())
    if args.selection_file is not None:
        selected.update(map(int, args.selection_file.read_text().split()))
        if not selected:
            parser.error("The orbit selection is empty")
    if args.split_saturation and args.mode != "complete":
        parser.error("--split-saturation requires --mode complete")
    if args.linear_determinants and not args.projected_coordinates:
        parser.error("--linear-determinants requires --projected-coordinates")
    if args.projective_cuts and args.mode != "complete":
        parser.error("--projective-cuts requires --mode complete")
    if args.incidence_symmetry and (not args.whole_orbit or args.mode != "complete"):
        parser.error("--incidence-symmetry requires a complete whole-orbit model")
    if args.pivot_certificates and (not args.whole_orbit or args.mode != "complete"):
        parser.error("--pivot-certificates requires a complete whole-orbit model")
    if args.canonical_support and args.target != 41:
        parser.error("--canonical-support requires the 41-line model")
    if args.degree_cuts and args.target != 41:
        parser.error("--degree-cuts requires the 41-line model")
    if args.exact and (not args.whole_orbit or args.mode != "complete" or args.split_saturation
                       or args.linear_determinants or args.midpoints):
        parser.error("--exact requires a complete whole-orbit model without order refinements or splits")
    if args.target == 41 and (not args.whole_orbit or args.mode != "complete" or args.canonical_masks):
        parser.error("The 41-line search requires a complete whole-orbit model without saturation masks")
    if args.whole_orbit:
        if args.exact_pivot:
            parser.error("--exact-pivot requires an anchored search")
        with args.orbits.open() as stream:
            eligibility = f"eligible_{args.target}"
            tasks = [dict(orbit=i, cycles=cycles, mates=mates, pivot=None, points=())
                     for i, row in enumerate(DictReader(stream))
                     if row.get(eligibility, "1") == "1" and (not selected or i in selected)
                     for cycles, mates in (read_matching(row),)]
    else:
        if not selected:
            parser.error("Provide --orbit selections for an anchored search")
        tasks = list(tasks_for(args.orbits, selected, False))
    cuts = read_projective_cuts(args.projective_cuts)
    restrictions = pivot_restrictions_for(args.pivot_certificates, tasks, args.target)
    if args.canonical_support and any(-1 not in task["mates"] for task in tasks):
        parser.error("--canonical-support requires six-diagonal classes")
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        work = [pool.submit(test, task, args.timeout, args.exact_pivot, args.alternate_normalization,
                            args.midpoints, args.canonical_masks, args.projected_coordinates, args.mode,
                            split_saturation=args.split_saturation, target=args.target,
                            linear_determinants=args.linear_determinants, exact=args.exact,
                            projective_cuts=cuts[task["orbit"]], incidence_symmetry=args.incidence_symmetry,
                            pivot_restrictions=restrictions.get(task["orbit"], ()),
                            canonical_support=args.canonical_support, degree_cuts=args.degree_cuts)
                for task in tasks]
        for future in as_completed(work):
            print(json.dumps(future.result(), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
