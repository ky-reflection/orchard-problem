"""Reject coordinate orders whose wiring sectors need too many ordinary swaps."""

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from contextlib import nullcontext
from csv import DictReader
from collections import defaultdict
import gzip
import json
from pathlib import Path
import signal
import subprocess
from time import monotonic

import z3

from grid_direction_symmetry import read_matching
from grid_six_order_sat import coordinate_labels
from grid_six_projected_order import ProjectedOrder
from grid_six_sector_bound import sector_constraints


SECTORS = ((0, 1, 1), (0, 2, 1), (1, 2, -1))


def sector_permutations(points):
    permutations = []
    for a, b, sign in SECTORS:
        entering = sorted(range(len(points)), key=lambda i: (points[i][a], sign * points[i][b]))
        leaving = sorted(range(len(points)), key=lambda i: (sign * points[i][b], points[i][a]))
        ranks = {point: position for position, point in enumerate(leaving)}
        permutations.append(tuple(ranks[point] for point in entering))
    return permutations


def coordinate_representatives(labels):
    representatives = []
    for axis in range(3):
        by_label = {}
        for i, point in enumerate(labels):
            by_label.setdefault(point[axis], i)
        representatives.append(tuple(by_label.values()))
    return representatives


def order_condition(order, ranks, axes):
    condition = []
    for axis in axes:
        for a, b in zip(ranks[axis], ranks[axis][1:]):
            sign = order.pairs[min(a, b), max(a, b)][axis]
            condition.append(sign if a < b else z3.Not(sign))
    return z3.And(*condition)


def setup(cycles, mates, timeout, alternate, canonical=False, ordinary_degree_cap=None,
          admitted_axis_orders=None):
    solver = z3.SolverFor("QF_LRA")
    solver.set(timeout=timeout)
    pivots = [i for i, mate in enumerate(mates) if mate >= 0]
    order = ProjectedOrder(solver, cycles, mates, pivots[-1] if alternate else pivots[0])
    labels = coordinate_labels(cycles, mates)
    sector_constraints(solver, order.pairs, labels, mates, ordinary_degree_cap)
    if admitted_axis_orders is not None:
        expected = [{point[axis] for point in labels} for axis in (0, 1)]
        for ranks in admitted_axis_orders:
            if len(ranks) != 2 or any(len(points) != len(expected[axis]) or
                    any(not 0 <= p < len(labels) for p in points) or
                    {labels[p][axis] for p in points} != expected[axis]
                    for axis, points in enumerate(ranks)):
                raise ValueError("A retained order must rank both complete directions")
        solver.add(z3.Or(*(order_condition(order, ranks, range(2)) for ranks in admitted_axis_orders)))
    if canonical:
        from grid_six_wiring_symmetry import restrict_orders

        restrict_orders(solver, order, cycles, mates, coordinate_representatives(labels))
    budget = [[z3.Bool(f"wiring_budget_{i}_{bound}") for bound in range(1, 12)] for i in range(3)]
    solver.add(z3.AtMost(*(b for sector in budget for b in sector), 11))
    for sector in budget:
        solver.add(*(z3.Implies(higher, lower) for lower, higher in zip(sector, sector[1:])))
    return solver, order, labels, budget


def add_exclusion(solver, order, ranks, budget, bounds, combined, learned):
    if not combined:
        solver.add(z3.Not(order_condition(order, ranks, range(3))))
        return
    for i, (a, b, _) in enumerate(SECTORS):
        lower = int(bounds[i]["bound"])
        key = (i, tuple(ranks[a]), tuple(ranks[b]))
        if lower > learned.get(key, 0):
            required = budget[i][lower - 1] if lower <= 11 else z3.BoolVal(False)
            solver.add(z3.Implies(order_condition(order, ranks, (a, b)), required))
            learned[key] = lower


def wiring_requests(wiring, nodes):
    return "".join(" ".join(map(str, (len(permutation), 11, nodes, *permutation))) + "\n"
                   for permutation in wiring)


def wiring_bounds(executable, wiring, nodes):
    data = wiring_requests(wiring, nodes)
    result = subprocess.run([str(executable)], input=data, text=True, capture_output=True, check=True)
    bounds = list(DictReader(result.stdout.splitlines()))
    if len(bounds) != len(wiring):
        raise ValueError("The wiring checker did not return a bound for each permutation")
    return bounds


def incidence_problem(cycles, mates, timeout, alternate, choices=None, ordinary_degree_cap=None):
    from grid_six_linear_order import grid_constraints
    from grid_six_partial_saturation import build

    solver = build(cycles, mates, None, timeout, False, alternate=alternate, midpoints=True,
                   mode="complete", target=41, degree_cuts=True, choices=choices,
                   ordinary_degree_cap=ordinary_degree_cap)
    points = grid_constraints(solver, cycles, mates, alternate)

    def condition(ranks):
        clauses = [points[a][axis] < points[b][axis]
                   for axis in range(3) for a, b in zip(ranks[axis], ranks[axis][1:])]
        reversed_clauses = [points[a][axis] > points[b][axis]
                            for axis in range(3) for a, b in zip(ranks[axis], ranks[axis][1:])]
        return z3.Or(z3.And(*clauses), z3.And(*reversed_clauses))

    return solver, condition


def incidence_checker(cycles, mates, timeout, alternate, ordinary_degree_cap=None):
    solver, condition = incidence_problem(cycles, mates, timeout, alternate,
                                          ordinary_degree_cap=ordinary_degree_cap)
    return lambda ranks: solver.check(condition(ranks))


def algebra_incidence_checker(cycles, mates, timeout, alternate, models, seeds, replay=False,
                              ordinary_degree_cap=None):
    import grid_global
    from grid_six_algebra_cuts import algebra_check, local_obstruction, projected_equations, small_core

    choices = {}
    solver, condition = incidence_problem(cycles, mates, timeout, alternate, choices, ordinary_degree_cap)
    variables, forbidden, equations = projected_equations(cycles, mates)
    fixed = 22 - mates.count(-1) // 2
    cuts = []
    cache = {}

    def add(triples, reason):
        solver.add(z3.Or(*(z3.Not(choices[t]) for t in triples)))
        cuts.append(dict(triples=triples, reason=reason))

    native = grid_global.native_groebner
    if replay:
        grid_global.native_groebner = None
    try:
        for cut in seeds:
            triples = tuple(map(tuple, cut["triples"]))
            reason = algebra_check(triples, variables, forbidden, equations,
                                   check_finite=cut["reason"] == "line_bound", target=41, fixed=fixed)
            if reason is None:
                raise ValueError("An incidence determinant cut did not replay")
            add(triples, reason)
    finally:
        grid_global.native_groebner = native

    def local(triples):
        if triples not in cache:
            cache[triples] = algebra_check(triples, variables, forbidden, equations,
                                          check_finite=False, target=41, fixed=fixed)
        return cache[triples]

    def check(ranks):
        hypothesis = condition(ranks)
        if not models:
            return solver.check(hypothesis)
        previous = signal.signal(signal.SIGALRM, grid_global.interrupt)
        signal.setitimer(signal.ITIMER_REAL, 60)
        try:
            for _ in range(models):
                verdict = solver.check(hypothesis)
                if verdict != z3.sat:
                    return verdict
                model = solver.model()
                used = tuple(t for t, literal in choices.items() if z3.is_true(model.eval(literal)))
                obstruction = local_obstruction(model, used, local)
                if obstruction is None:
                    reason = algebra_check(used, variables, forbidden, equations, target=41, fixed=fixed)
                    if reason is None:
                        return z3.sat
                else:
                    used, reason = obstruction
                if reason in ("unit", "coincidence"):
                    used = small_core(used, variables, forbidden, equations)
                    reason = local(tuple(used))
                    if reason is None:
                        raise ArithmeticError("The determinant core did not imply its obstruction")
                add(used, reason)
            return solver.check(hypothesis)
        except grid_global.Deadline:
            return z3.unknown
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, previous)

    return check, cuts


def pattern_checker(cycles, mates, replay=False):
    import grid_global
    from grid_six_algebra_cuts import algebra_check, projected_equations
    from grid_wiring_patterns import PatternBudget, crossing_patterns

    variables, forbidden, equations = projected_equations(cycles, mates)
    fixed = 22 - mates.count(-1) // 2
    cache = {}

    def check(ranks, bounds):
        previous = signal.signal(signal.SIGALRM, grid_global.interrupt)
        signal.setitimer(signal.ITIMER_REAL, 30)
        native = grid_global.native_groebner
        if replay:
            grid_global.native_groebner = None
        try:
            patterns = crossing_patterns(ranks, [int(b["bound"]) for b in bounds], SECTORS)
            for triples in patterns:
                if len(triples) != 41 - fixed:
                    raise ValueError("The wiring pattern does not give the required finite triple count")
                if triples not in cache:
                    cache[triples] = algebra_check(triples, variables, forbidden, equations, target=41, fixed=fixed)
                if cache[triples] is None:
                    return None
            return len(patterns)
        except (PatternBudget, grid_global.Deadline):
            return None
        finally:
            grid_global.native_groebner = native
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, previous)

    return check


def search(orbit, cycles, mates, executable, samples, timeout, nodes, alternate, combined, check_incidence,
           algebra_models=0, incidence_seeds=(), canonical=False, wired_patterns=False, ordinary_degree_cap=None,
           admitted_axis_orders=None):
    start = monotonic()
    solver, order, labels, budget = setup(cycles, mates, timeout, alternate, canonical, ordinary_degree_cap,
                                         admitted_axis_orders)
    representatives = coordinate_representatives(labels)
    rejected = []
    joint_exclusions = []
    pattern_exclusions = []
    incidence_algebra = []
    exact_cover = None
    wired_cover = None

    def finish(status, bounds=(), orders=()):
        return dict(orbit=orbit, pivot=None, target=41, mode="wiring", status=status, combined=combined,
                    order_exclusions=rejected, joint_exclusions=joint_exclusions, bounds=bounds, orders=orders,
                    incidence_algebra=incidence_algebra, canonical_orders=canonical,
                    ordinary_degree_cap=ordinary_degree_cap,
                    admitted_axis_orders=admitted_axis_orders,
                    pattern_exclusions=pattern_exclusions,
                    seconds=round(monotonic() - start, 3))

    cached = {}
    learned = {}
    with subprocess.Popen([str(executable)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as process:
        responses = DictReader(process.stdout)
        for _ in range(samples):
            verdict = solver.check()
            if verdict != z3.sat:
                return finish(str(verdict))
            model = solver.model()
            ranks = [sorted(points, key=lambda i: model.eval(order.points[i][axis]).as_fraction())
                     for axis, points in enumerate(representatives)]
            coordinates = symbolic_ranks(ranks, labels)
            wiring = sector_permutations(coordinates)
            missing = list(dict.fromkeys(p for p in wiring if p not in cached))
            if missing:
                process.stdin.write(wiring_requests(missing, nodes))
                process.stdin.flush()
                for permutation in missing:
                    cached[permutation] = next(responses)
            bounds = [cached[p] for p in wiring]
            if sum(int(row["bound"]) for row in bounds) <= 11:
                if wired_patterns:
                    if wired_cover is None:
                        wired_cover = pattern_checker(cycles, mates)
                    count = wired_cover(coordinates, bounds)
                    if count is not None:
                        pattern_exclusions.append(dict(orders=ranks, permutations=wiring, bounds=bounds,
                                                       excluded_patterns=count))
                        solver.add(z3.Not(order_condition(order, ranks, range(3))))
                        continue
                if not check_incidence:
                    return finish("order_model", bounds, ranks)
                if exact_cover is None:
                    if algebra_models:
                        exact_cover, incidence_algebra = algebra_incidence_checker(
                            cycles, mates, timeout, alternate, algebra_models, incidence_seeds,
                            ordinary_degree_cap=ordinary_degree_cap)
                    else:
                        exact_cover = incidence_checker(cycles, mates, timeout, alternate, ordinary_degree_cap)
                verdict = exact_cover(ranks)
                if verdict != z3.unsat:
                    return finish("incidence_model" if verdict == z3.sat else "incidence_budget", bounds, ranks)
                joint_exclusions.append(ranks)
                solver.add(z3.Not(order_condition(order, ranks, range(3))))
                continue
            rejected.append({"permutations": wiring, "bounds": bounds, "orders": ranks})
            add_exclusion(solver, order, ranks, budget, bounds, combined, learned)
    return finish("order_budget")


def symbolic_ranks(orders, labels):
    if len(orders) != 3:
        raise ValueError("The certificate must order the three coordinate directions")
    lookup = []
    for axis, representatives in enumerate(orders):
        ranks = {labels[p][axis]: i for i, p in enumerate(representatives)}
        if len(ranks) != len(representatives) or ranks.keys() != {p[axis] for p in labels}:
            raise ValueError("The certificate does not order every coordinate label exactly once")
        lookup.append(ranks)
    return [tuple(lookup[axis][label] for axis, label in enumerate(point)) for point in labels]


def verify(record, cycles, mates, executable, timeout, nodes, alternate=True, expected_axis_orders=None):
    cap = record.get("ordinary_degree_cap")
    if cap not in (None, 4):
        raise ValueError("The 41-line degree cap must be four")
    admitted = record.get("admitted_axis_orders")
    if admitted is not None and admitted != expected_axis_orders:
        raise ValueError("The retained axis orders must agree with the exhaustive axis census")
    solver, order, labels, budget = setup(cycles, mates, timeout, alternate, record.get("canonical_orders", False),
                                         cap, admitted)
    certificates = record["order_exclusions"]
    pattern_exclusions = record.get("pattern_exclusions", [])
    trace = [*certificates, *pattern_exclusions]
    all_wiring = []
    for row in trace:
        ranks = symbolic_ranks(row["orders"], labels)
        wiring = sector_permutations(ranks)
        if wiring != [tuple(p) for p in row["permutations"]]:
            raise ValueError("The coordinate orders and permutations disagree")
        all_wiring.extend(wiring)
    bounds = iter(wiring_bounds(executable, all_wiring, nodes))
    learned = {}
    wired_cover = None
    for row in trace:
        replayed = [next(bounds) for _ in SECTORS]
        if len(row["bounds"]) != len(SECTORS):
            raise ValueError("The certificate must bound every wiring sector")
        if any(int(a["bound"]) < int(b["bound"]) for a, b in zip(replayed, row["bounds"])):
            raise ValueError("An ordinary crossing lower bound did not replay")
        # A chart normalized on a different pair may multiply coordinates by
        # a negative common scale. Reversing both ends of a sector preserves
        # its minimum: reflect the positions and complement the wire ranks.
        reflected = [ranks[::-1] for ranks in row["orders"]]
        if "excluded_patterns" in row:
            if wired_cover is None:
                wired_cover = pattern_checker(cycles, mates, replay=True)
            count = wired_cover(symbolic_ranks(row["orders"], labels), row["bounds"])
            if count != row["excluded_patterns"]:
                raise ValueError("The determinant exclusions of the wiring patterns did not replay")
            solver.add(z3.Not(order_condition(order, row["orders"], range(3))))
            solver.add(z3.Not(order_condition(order, reflected, range(3))))
        else:
            if sum(int(b["bound"]) for b in row["bounds"]) <= 11:
                raise ValueError("The recorded wiring lower bounds do not exclude this order")
            add_exclusion(solver, order, row["orders"], budget, row["bounds"], record["combined"], learned)
            add_exclusion(solver, order, reflected, budget, row["bounds"], record["combined"], learned)
    joint_orders = record.get("joint_exclusions", [])
    if joint_orders:
        cuts = record.get("incidence_algebra", [])
        if cuts:
            exact_cover, _ = algebra_incidence_checker(cycles, mates, timeout, alternate, 0, cuts, replay=True,
                                                       ordinary_degree_cap=cap)
        else:
            exact_cover = incidence_checker(cycles, mates, timeout, alternate, cap)
        for ranks in joint_orders:
            symbolic_ranks(ranks, labels)
            if exact_cover(ranks) != z3.unsat:
                raise ValueError(f"An incidence order did not replay for class {record['orbit']}")
            solver.add(z3.Not(order_condition(order, ranks, range(3))))
            solver.add(z3.Not(order_condition(order, [r[::-1] for r in ranks], range(3))))
    verdict = solver.check()
    if verdict == z3.sat:
        raise ValueError(f"Replayed class {record['orbit']} admits a feasible order")
    return dict(orbit=record["orbit"], pivot=None, target=41, mode="wiring", status=str(verdict),
                verified_orders=len(trace) + len(joint_orders), ordinary_degree_cap=cap,
                admitted_axis_order_count=len(admitted) if admitted is not None else None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbits", type=Path)
    parser.add_argument("--wiring", type=Path, required=True)
    parser.add_argument("--selection-file", type=Path)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--proof-output", type=Path, help="archive complete exclusions in a gzip JSONL file")
    parser.add_argument("--samples", type=int, default=25)
    parser.add_argument("--timeout", type=int, default=4000)
    parser.add_argument("--nodes", type=int, default=200000)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--alternate-normalization", action="store_true")
    parser.add_argument("--whole-order-cuts", action="store_true")
    parser.add_argument("--check-incidence", action="store_true")
    parser.add_argument("--algebra-models", type=int, default=0)
    parser.add_argument("--incidence-seeds", type=Path)
    parser.add_argument("--canonical-orders", action="store_true")
    parser.add_argument("--wired-patterns", action="store_true")
    parser.add_argument("--ordinary-degree-cap", type=int, choices=(4,),
                        help="apply the proved 41-line bound on individual ordinary degrees")
    parser.add_argument("--axis-order-file", type=Path, help="rank pairs retained by the exhaustive axis census")
    args = parser.parse_args()
    selected = set(map(int, args.selection_file.read_text().split())) if args.selection_file else None
    recorded = None
    if args.verify:
        opener = gzip.open if args.verify.suffix == ".gz" else open
        with opener(args.verify, "rt") as stream:
            recorded = {r["orbit"]: r for r in map(json.loads, stream)
                        if r["status"] == "unsat" and (selected is None or r["orbit"] in selected)}
        selected = recorded.keys()
    if not selected:
        parser.error("Select at least one class")
    admitted = {}
    if args.axis_order_file:
        with args.axis_order_file.open() as stream:
            admitted = {row["orbit"]: row["axis_orders"] for row in map(json.loads, stream)}
        if not selected <= admitted.keys() or any(not admitted[i] for i in selected):
            parser.error("Every selected orbit must have a nonempty retained order list")
    if args.proof_output and (args.verify or args.proof_output.suffix != ".gz"):
        parser.error("--proof-output requires a .gz file and a new search")
    if args.algebra_models and not args.check_incidence:
        parser.error("--algebra-models requires --check-incidence")
    if args.incidence_seeds and not args.algebra_models:
        parser.error("--incidence-seeds requires a positive --algebra-models budget")
    seeds = defaultdict(list)
    if args.incidence_seeds:
        opener = gzip.open if args.incidence_seeds.suffix == ".gz" else open
        with opener(args.incidence_seeds, "rt") as stream:
            for row in map(json.loads, stream):
                if row["orbit"] in selected:
                    seeds[row["orbit"]].extend(row["cuts"])
    with args.orbits.open() as stream:
        cases = [(i, *read_matching(row)) for i, row in enumerate(DictReader(stream)) if i in selected]
    if len(cases) != len(selected) or any(mates.count(-1) != 2 for _, _, mates in cases):
        parser.error("Select indices from the six-diagonal table")
    archive = gzip.open(args.proof_output, "wt") if args.proof_output else nullcontext()
    with archive as proofs, ProcessPoolExecutor(max_workers=args.jobs) as pool:
        if recorded is None:
            runs = [pool.submit(search, *case, args.wiring.resolve(), args.samples, args.timeout, args.nodes,
                                args.alternate_normalization, not args.whole_order_cuts, args.check_incidence,
                                args.algebra_models, seeds[case[0]], args.canonical_orders, args.wired_patterns,
                                args.ordinary_degree_cap, admitted.get(case[0]))
                    for case in cases]
        else:
            runs = [pool.submit(verify, recorded[i], cycles, mates, args.wiring.resolve(),
                                args.timeout, args.nodes, expected_axis_orders=admitted.get(i))
                    for i, cycles, mates in cases]
        for run in as_completed(runs):
            row = run.result()
            if proofs is not None:
                if row["status"] == "unsat":
                    proofs.write(json.dumps(row, sort_keys=True) + "\n")
                    proofs.flush()
                row["orders_excluded"] = len(row.pop("order_exclusions")) + len(row.pop("joint_exclusions"))
                row["incidence_algebra_cuts"] = len(row.pop("incidence_algebra"))
                row["wired_orders_excluded"] = len(row.pop("pattern_exclusions"))
            print(json.dumps(row, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
