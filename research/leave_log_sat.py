"""Require a nonconstant log-distance kernel over the field of two elements."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from contextlib import ExitStack
from functools import cache
from hashlib import sha256
from itertools import combinations, islice, product
import json
from pathlib import Path
import sys
from time import perf_counter

from pysat.solvers import Solver

from grid_affine_signs import affine_chart_formula
from grid_cycle_cover_sat import closed_cycle_clauses, cycle_third_options
from grid_incidence_obstructions import (conic_obstruction, excluded_four_cycles, excluded_three_cycles,
                                         excluded_two_disjoint_cycles, same_neighbor_chart_cycles)
from grid_log_distances import certificate_premises, equal_distance_obstruction
from leave_axis_obstructions import axis_clauses
from leave_chart_matchings import interchangeable_pairs, matchings
from leave_affine_refutations import LearnedAffineCuts
from leave_incidence_sat import checkpoint, conic_clause, incidence_clauses, initialize, leaf_chart_bound, model_cuts, model_table
from leave_quadratic_gaps import find_certificate as find_quadratic_gap, quadratic_gap_clause


ODD_ASSIGNMENTS = [bits for bits in product((0, 1), repeat=4) if sum(bits) % 2]
CYCLE_SEEDS = ()
CYCLE_SEED_DIGEST = None
CLOSED_CYCLES = ()
CLOSED_CYCLE_TRIPLES = 0


def chart_layout(graph):
    infinity = tuple(graph["infinity_triple"])
    finite = sorted(set(range(graph["vertices"])) - set(infinity))
    singletons = []
    for direction in infinity:
        point, = (b if a == direction else a for a, b in graph["edges"] if direction in (a, b))
        singletons.append(point)
    return infinity, finite, singletons


def relations(infinity, finite, variables):
    def distance(axis, a, b):
        return axis, tuple(sorted((a, b)))

    for axis, direction in enumerate(infinity):
        others = [k for k in range(3) if k != axis]
        for a, b in combinations(finite, 2):
            line = variables.get(tuple(sorted((direction, a, b))))
            if line is None:
                continue
            yield line, ((distance(axis, a, b), 1),)
            for point in finite:
                if point in (a, b):
                    continue
                left, right = distance(axis, a, point), distance(axis, b, point)
                yield line, ((left, 1), (right, -1))
            left, right = (distance(other, a, b) for other in others)
            yield line, ((left, 1), (right, -1))

    for triple in combinations(finite, 3):
        line = variables.get(triple)
        if line is None:
            continue
        pairs = tuple(combinations(triple, 2))
        for axis in (1, 2):
            for pair in pairs[1:]:
                yield line, (((0, pairs[0]), 1), ((0, pair), -1),
                             ((axis, pairs[0]), -1), ((axis, pair), 1))


def kernel_clauses(graph, variables, top_id):
    infinity, finite, singletons = chart_layout(graph)
    keys = [(axis, pair) for axis in range(3) for pair in combinations(finite, 2)]
    bits = {key: i for i, key in enumerate(keys, top_id + 1)}
    clauses = []
    for line, row in relations(infinity, finite, variables):
        row_variables = [bits[key] for key, _ in row]
        if len(row_variables) == 1:
            clauses.append([-line, -row_variables[0]])
        elif len(row_variables) == 2:
            left, right = row_variables
            clauses.extend(([-line, -left, right], [-line, left, -right]))
        else:
            clauses.extend([-line, *(-v if bit else v for v, bit in zip(row_variables, forbidden))]
                           for forbidden in ODD_ASSIGNMENTS)

    singleton = singletons[0]
    other = next(p for p in finite if p != singleton)
    # Adding the constant kernel vector toggles every nonzero distance
    # entry and leaves the dummy entries for tied pairs at zero.
    clauses.extend(([-bits[0, tuple(sorted((singleton, other)))]], list(bits.values())))
    return clauses


def log_cut(triples, graph, variables):
    infinity = tuple(graph["infinity_triple"])
    at_infinity = set(infinity)
    proof = equal_distance_obstruction(triples, infinity, graph["vertices"])
    if proof is None:
        return None
    required, absent, _ = certificate_premises(triples, infinity, graph["vertices"], proof)
    short = [-variables[t] for t in required] + [variables[t] for t in absent if t in variables]
    finite = [t for t in triples if at_infinity.isdisjoint(t)]
    used = {index // 4 for identity in proof["identities"] for index, _ in identity["terms"] if index < 4 * len(finite)}
    fixed_chart = [t for t in triples if not at_infinity.isdisjoint(t)]
    fixed_chart.extend(finite[i] for i in used)
    if len(short) < len(fixed_chart):
        return tuple(sorted(short))
    return tuple(sorted(-variables[t] for t in fixed_chart))


def collect_cycle_seeds(directory, graph, complete_degrees, four_cycles, two_cycles, *, expand_thirds=False):
    variables, _ = initialize(graph)
    options = cycle_third_options(graph, variables) if expand_thirds else None
    clauses = set()
    models = 0
    for path in sorted(directory.glob("case-*.jsonl")):
        with path.open(encoding="utf-8") as stream:
            recorded = json.loads(next(stream))["graph"]
            if any(recorded.get(key) != graph.get(key) for key in ("vertices", "edges")):
                continue
            for record in stream:
                if not record.endswith("\n"):
                    continue
                triples = tuple(map(tuple, json.loads(record)))
                third = model_table(triples, variables, recorded)
                models += 1
                for degree, infinity, cycles in same_neighbor_chart_cycles(third):
                    widths = tuple(len(cycle) // 2 for cycle in cycles)
                    selected = []
                    if degree in complete_degrees:
                        selected.extend((cycle,) for size, cycle in zip(widths, cycles) if size == 3)
                    if four_cycles:
                        selected.extend((cycle,) for size, cycle in zip(widths, cycles) if size == 4)
                    if two_cycles and len(widths) >= 3 and widths[:2] == (2, 2):
                        selected.extend(combinations(cycles[:widths.count(2)], 2))
                    for parts in selected:
                        lines = [triple for cycle in parts for triple in cycle]
                        literals = [-variables[triple] for triple in lines]
                        if options is None:
                            literals.append(-variables[infinity])
                        else:
                            # A cycle point is already paired with both leaves. The third
                            # point of their line must be outside the cycle and use an open chart.
                            cycle = parts[0]
                            first, = set(cycle[0]).intersection(cycle[2])
                            second, = set(cycle[1]).intersection(cycle[3])
                            axis = tuple(sorted((first, second)))
                            used = {p for line in lines for p in line}
                            degrees = complete_degrees if len(parts) == 1 and len(cycle) == 6 else (1, 3)
                            literals.extend(lit for last, lit, degree in options[axis][1]
                                            if last not in used and degree not in degrees)
                        clauses.add(tuple(sorted(literals)))
    if not clauses:
        raise ValueError(f"No valid shared cycle clauses were derived from {directory}")
    clauses = tuple(sorted(clauses))
    digest = sha256(json.dumps(clauses, separators=(",", ":")).encode()).hexdigest()
    return clauses, digest, models


def initialize_cycle_constraints(clauses, digest, cycle_graph):
    global CYCLE_SEEDS, CYCLE_SEED_DIGEST, CLOSED_CYCLES, CLOSED_CYCLE_TRIPLES
    CYCLE_SEEDS, CYCLE_SEED_DIGEST = clauses, digest
    if cycle_graph:
        variables, _ = initialize(cycle_graph)
        CLOSED_CYCLE_TRIPLES = len(variables)
        CLOSED_CYCLES = closed_cycle_clauses(cycle_graph, variables, CLOSED_CYCLE_TRIPLES)


@cache
def shifted_cycle_clauses(top_id):
    extra = top_id - CLOSED_CYCLE_TRIPLES
    return [[lit if abs(lit) <= CLOSED_CYCLE_TRIPLES else lit + (extra if lit > 0 else -extra)
             for lit in clause] for clause in CLOSED_CYCLES]


def write_terminal_cnf(path, clauses):
    target = path.with_suffix(".excluded.cnf")
    temporary = target.with_suffix(".pending.cnf")
    highest = max(abs(lit) for clause in clauses for lit in clause)
    digest = sha256()
    with temporary.open("wb") as stream:
        header = f"p cnf {highest} {len(clauses)}\n".encode("ascii")
        stream.write(header)
        digest.update(header)
        for clause in clauses:
            line = (" ".join(map(str, (*clause, 0))) + "\n").encode("ascii")
            stream.write(line)
            digest.update(line)
    temporary.replace(target)
    return {"terminal_cnf": target.name, "terminal_cnf_sha256": digest.hexdigest()}


def solve_case(task):
    (index, cube, graph, fixed, ordinary_orders, models, conflicts, name, exact, additive, quadratic,
     timeout, directory, degree_three_digest, four_cycle_digest, degree_one_digest, two_cycles, affine_signs,
     affine_seeds, affine_incidence_symmetry, affine_core_transport, nine_point_cuts, incidence_first) = task
    complete_degrees = tuple(degree for degree, digest in ((1, degree_one_digest), (3, degree_three_digest)) if digest)
    cycle_kind = "audited_three_cycle" if degree_one_digest else "degree_three_cycle"
    start = perf_counter()
    if affine_signs:
        variables, clauses = affine_chart_formula(graph, fixed, incidence_symmetry=affine_incidence_symmetry)
    else:
        variables, clauses = initialize(graph, ordered_chart=ordinary_orders, fixed=fixed)
    clauses.extend([variables[tuple(t)]] for t in fixed)
    clauses.extend(CYCLE_SEEDS)
    axis_obstructions = {}
    if fixed:
        early, axis_obstructions = axis_clauses(graph, variables, fixed, closed_charts=True,
                                                degree_three_complete=bool(degree_three_digest),
                                                degree_one_complete=bool(degree_one_digest),
                                                four_cycles_closed=bool(four_cycle_digest),
                                                two_cycles_closed=two_cycles)
        clauses.extend(early)
        if nine_point_cuts:
            from grid_nine_point_obstructions import find_nine_point_obstruction, fixed_nine_point_clauses

            nine_point = fixed_nine_point_clauses(graph, variables, fixed)
            clauses.extend(nine_point)
            axis_obstructions.update(Counter(nine_point.values()))
    choices, _ = leaf_chart_bound(graph)
    incidence_counts = Counter()

    def derive(triples, third=None):
        if third is None:
            third = model_table(triples, variables, graph)
        if complete_degrees:
            shorter = {tuple(sorted(-variables[t] for t in premises))
                       for premises in islice(excluded_three_cycles(third, complete_degrees), 16)}
            if shorter:
                incidence_counts[cycle_kind] += len(shorter)
                return sorted(shorter)
        if two_cycles:
            shorter = {tuple(sorted(-variables[t] for t in premises))
                       for premises in islice(excluded_two_disjoint_cycles(third), 16)}
            if shorter:
                incidence_counts["two_disjoint_cycles"] += len(shorter)
                return sorted(shorter)
        if four_cycle_digest:
            shorter = {tuple(sorted(-variables[t] for t in premises))
                       for premises in islice(excluded_four_cycles(third), 16)}
            if shorter:
                incidence_counts["four_cycle"] += len(shorter)
                return sorted(shorter)
        short = incidence_clauses(third, triples, variables, 16)
        if short:
            incidence_counts.update(short.values())
            return list(short)
        if quadratic and (witness := find_quadratic_gap(triples, graph["infinity_triple"], graph["vertices"])):
            cut = quadratic_gap_clause(witness, graph["infinity_triple"], graph["vertices"], variables)
            incidence_counts["quadratic_gap"] += 1
            return [cut]
        reason = log_cut(triples, graph, variables)
        if reason is not None:
            return [reason]
        return list(model_cuts(triples, variables, graph, 512, "polynomial", choices))

    suffix = "" if cube is None else f"-cube-{cube:05d}"
    path = None if directory is None else directory / f"case-{index:04d}{suffix}.jsonl"
    metadata = dict(version=2, graph=graph, fixed=fixed, ordered_chart=ordinary_orders, exact=exact)
    if CYCLE_SEED_DIGEST:
        metadata["cycle_seeds"] = CYCLE_SEED_DIGEST
    if CLOSED_CYCLES:
        metadata["closed_cycle_kernel"] = True
    if affine_signs:
        metadata["affine_signs"] = True
    if affine_incidence_symmetry:
        metadata["affine_incidence_symmetry"] = True
    seed_payload = affine_seeds.read_bytes() if affine_seeds else None
    if seed_payload:
        metadata["learned_affine_seeds"] = sha256(seed_payload).hexdigest()
    if affine_core_transport:
        metadata["affine_core_transport"] = True
    if nine_point_cuts:
        metadata["nine_point_cuts"] = True
    if incidence_first:
        metadata["incidence_first"] = True
    if additive:
        metadata["additive"] = True
    if quadratic:
        metadata["quadratic_gaps"] = True
    if degree_three_digest:
        metadata["degree_three_archive"] = degree_three_digest
    if four_cycle_digest:
        metadata["four_cycle_archive"] = four_cycle_digest
    if two_cycles:
        metadata["two_disjoint_cycles"] = True
    if degree_one_digest:
        metadata["degree_one_archive"] = degree_one_digest
    cuts = 0
    with ExitStack() as stack:
        stream, records = stack.enter_context(checkpoint(path, metadata))
        affine = (stack.enter_context(LearnedAffineCuts(graph, variables, seed_payload, path,
                                                       fixed if affine_core_transport else ())) if seed_payload else None)
        if affine:
            clauses.extend(affine.seeds)

        def cuts_for(triples, new):
            third = model_table(triples, variables, graph) if nine_point_cuts or incidence_first else None
            if incidence_first and (short := incidence_clauses(third, triples, variables, 16)):
                incidence_counts.update(short.values())
                return list(short)
            if nine_point_cuts:
                if obstruction := find_nine_point_obstruction(third, triples):
                    kind, premises = obstruction
                    incidence_counts[kind] += 1
                    return [tuple(sorted(-variables[t] for t in premises))]
            if incidence_first and graph["vertices"] == 20 and len(triples) == 58:
                if conic := conic_obstruction(third, triples):
                    incidence_counts["conic"] += 1
                    return [conic_clause(variables, conic)]
            if affine and not affine_signs:
                clause = affine.clause(triples, new)
                if clause is not None:
                    incidence_counts["affine_core"] += 1
                    return [clause]
            return derive(triples, third)

        for record in records:
            derived = cuts_for(tuple(map(tuple, json.loads(record))), False)
            if not derived:
                raise ValueError(f"A checkpoint model has no reproducible cut: {path}")
            clauses.extend(derived)
            cuts += len(derived)
        if exact:
            solver = exact_solver(graph, variables, clauses, timeout, additive)
        else:
            highest = max(abs(lit) for clause in clauses for lit in clause)
            clauses.extend(kernel_clauses(graph, variables, highest))
            if CLOSED_CYCLES:
                highest = max(abs(lit) for clause in clauses for lit in clause)
                clauses.extend(shifted_cycle_clauses(highest))
            solver = parity_solver(clauses, name, conflicts)
        status = "model_budget"
        processed = replayed = len(records)
        try:
            while processed < models:
                result, add = next(solver)
                if result is False or result is None:
                    status = "excluded" if result is False else "budget"
                    break
                triples = tuple(t for t, v in variables.items() if result(v))
                processed += 1
                derived = cuts_for(triples, True)
                if not derived:
                    return dict(index=index, cube=cube, status="candidate", models=processed, replayed=replayed,
                                cuts=cuts, triples=triples,
                                eight_point_cuts=incidence_counts["eight_points"],
                                incidence_cuts=dict(incidence_counts), axis_obstructions=axis_obstructions,
                                affine_outcomes=dict(affine.outcomes) if affine else {},
                                seconds=perf_counter()-start)
                add(derived)
                if path is not None and not exact:
                    clauses.extend(derived)
                cuts += len(derived)
                if stream is not None:
                    stream.write((json.dumps(triples, separators=(",", ":")) + "\n").encode())
                    stream.flush()
        finally:
            solver.close()
    terminal = write_terminal_cnf(path, clauses) if status == "excluded" and path is not None and not exact else {}
    return dict(index=index, cube=cube, status=status, models=processed, replayed=replayed, cuts=cuts,
                eight_point_cuts=incidence_counts["eight_points"],
                incidence_cuts=dict(incidence_counts), axis_obstructions=axis_obstructions,
                affine_outcomes=dict(affine.outcomes) if affine else {},
                seconds=perf_counter()-start, **terminal)


def parity_solver(clauses, name, conflicts):
    with Solver(name=name, bootstrap_with=clauses) as solver:
        while True:
            solver.conf_budget(conflicts)
            verdict = solver.solve_limited()
            if verdict is True:
                positive = {literal for literal in solver.get_model() if literal > 0}
                yield positive.__contains__, solver.append_formula
            else:
                yield verdict, None


def distance_triangles(infinity, finite, variables):
    """Yield triples of positive distances unless one of the guard ties holds."""
    def ties(pairs):
        return [variables[t] for t in pairs if t in variables]

    for axis, direction in enumerate(infinity):
        for triangle in combinations(finite, 3):
            pairs = tuple(combinations(triangle, 2))
            yield ties(tuple(sorted((a, b, direction))) for a, b in pairs), [(axis, pair) for pair in pairs]
    for pair in combinations(finite, 2):
        yield ties(tuple(sorted((*pair, direction))) for direction in infinity), [(k, pair) for k in range(3)]


def exact_solver(graph, variables, clauses, timeout, additive=False):
    import z3

    infinity, finite, singletons = chart_layout(graph)
    top = max(abs(lit) for clause in clauses for lit in clause)
    booleans = {v: z3.Bool(f"p_{v}") for v in range(1, top + 1)}
    literals = {**booleans, **{-v: z3.Not(b) for v, b in booleans.items()}}
    logs = {(axis, pair): z3.Real(f"d_{axis}_{pair[0]}_{pair[1]}")
            for axis in range(3) for pair in combinations(finite, 2)}
    solver = z3.SolverFor("QF_LRA")
    solver.set(timeout=timeout)

    def add(new_clauses):
        solver.add(*(z3.Or(*(literals[v] for v in clause)) for clause in new_clauses))

    add(clauses)
    solver.add(*(z3.Implies(booleans[line], z3.Sum([coefficient * logs[key] for key, coefficient in row]) == 0)
                 for line, row in relations(infinity, finite, variables)))
    for axis, (direction, center) in enumerate(zip(infinity, singletons)):
        for a, b, c in combinations((p for p in finite if p != center), 3):
            tied = [booleans[v] for p, q in combinations((a, b, c), 2)
                    if (v := variables.get(tuple(sorted((p, q, direction))))) is not None]
            x, y, z = (logs[axis, tuple(sorted((center, p)))] for p in (a, b, c))
            solver.add(z3.Or(*tied, x != y, x != z))
    if additive:
        for tied, distances in distance_triangles(infinity, finite, variables):
            x, y, z = (logs[d] for d in distances)
            solver.add(z3.Or(*(booleans[v] for v in tied), z3.And(x > y, x > z),
                             z3.And(y > x, y > z), z3.And(z > x, z > y)))
    anchor = singletons[0]
    other = next(p for p in finite if p != anchor)
    solver.add(logs[0, tuple(sorted((anchor, other)))] == 0)
    while True:
        verdict = solver.check()
        if verdict == z3.sat:
            model = solver.model()
            yield lambda v: z3.is_true(model.eval(booleans[v], model_completion=True)), add
        else:
            yield False if verdict == z3.unsat else None, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("charts", type=Path)
    parser.add_argument("--case", type=int, action="append")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--models", type=int, default=1000)
    parser.add_argument("--conflicts", type=int, default=150000)
    parser.add_argument("--ordered-chart", action="store_true")
    parser.add_argument("--affine-signs", action="store_true", help="enforce determinant sign relations in the ordered projection chart")
    parser.add_argument("--learn-affine", type=Path, help="recheck saved affine cores and learn more in the incidence-only search")
    parser.add_argument("--transport-affine", action="store_true", help="align saved affine cores to each fixed matching by relabeling twins")
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--exact", action="store_true", help="use rational log equations and singleton distance constraints")
    parser.add_argument("--additive", action="store_true", help="require a unique longest distance in each positive additive triple")
    parser.add_argument("--quadratic-gaps", action="store_true", help="check order-independent quadratic gap identities")
    parser.add_argument("--degree-three-archive", type=Path, help="check this complete 3+5 archive before pruning degree-three cycles")
    parser.add_argument("--four-cycle-archive", type=Path, help="check both 4+4 and 2+2+4 at both degrees before pruning four-cycles")
    parser.add_argument("--degree-one-archive", type=Path, help="check this complete 3+5 archive before pruning degree-one cycles")
    parser.add_argument("--two-cycle-cuts", action="store_true", help="also verify 2+2+2+2 at both degrees before pruning pairs of 2-cycles")
    parser.add_argument("--seed-cycles", type=Path, help="rederive shared short cycle clauses from this chart's saved incidence models")
    parser.add_argument("--cycle-third-options", action="store_true", help="seed clauses covering every possible third point of the leaf pair")
    parser.add_argument("--closed-cycle-kernel", action="store_true", help="require support 8 or 2+6 in every qualifying common-neighbor chart")
    parser.add_argument("--timeout", type=int, default=30000, help="SMT milliseconds per exact search iteration")
    fixed_matchings = parser.add_mutually_exclusive_group()
    fixed_matchings.add_argument("--axis-cube", type=int, action="append", help="fix a representative matching for the first axis")
    fixed_matchings.add_argument("--axis-orbit-cover", type=Path, help="replay a chart orbit cover and search its representatives")
    parser.add_argument("--fixed-axis", type=int, choices=(0, 1, 2), default=0,
                        help="choose which point of the infinity triple has a fixed matching")
    parser.add_argument("--axis-pair-symmetry", action="store_true", help="normalize interchangeable pairs in a fixed matching")
    parser.add_argument("--nine-point-cuts", action="store_true", help="exclude two nine-point obstructions in a fixed matching")
    parser.add_argument("--incidence-first", action="store_true", help="try short incidence and conic proofs before affine cores")
    parser.add_argument("--checkpoint-dir", type=Path)
    args = parser.parse_args()
    catalogue = json.loads(args.charts.read_text())["graphs"]
    if args.axis_orbit_cover is not None:
        from leave_chart_matchings import verify_orbit_cover

        if args.case is None or len(args.case) != 1 or not 0 <= args.case[0] < len(catalogue):
            parser.error("A matching orbit cover requires one chart")
        report = json.loads(args.axis_orbit_cover.read_bytes())
        if (report["case"], report["fixed_axis"]) != (args.case[0], args.fixed_axis):
            parser.error("The matching orbit cover names a different chart or fixed axis")
        graph = catalogue[args.case[0]]
        axis = graph["infinity_triple"][args.fixed_axis]
        args.axis_cube = verify_orbit_cover(graph, axis, report["rows"])
    if args.additive and not args.exact:
        parser.error("The additive distance constraints require --exact")
    if args.affine_signs and (not args.ordered_chart or args.exact):
        parser.error("Affine sign constraints require an ordered SAT chart")
    if args.learn_affine and (args.exact or args.case is None or len(args.case) != 1):
        parser.error("Using affine cores requires one SAT chart")
    if args.transport_affine and (args.learn_affine is None or args.axis_cube is None):
        parser.error("Affine core transport requires saved cores and fixed matching orbits")
    if args.two_cycle_cuts and args.four_cycle_archive is None:
        parser.error("The two-cycle cuts require --four-cycle-archive")
    if args.seed_cycles and (args.case is None or len(args.case) != 1):
        parser.error("Cycle seeds require exactly one chart")
    if args.cycle_third_options and args.seed_cycles is None:
        parser.error("Third-point options require --seed-cycles")
    if args.closed_cycle_kernel and (args.exact or args.case is None or len(args.case) != 1
                                     or not all((args.degree_one_archive, args.degree_three_archive, args.two_cycle_cuts))):
        parser.error("The closed-cycle kernel requires one SAT chart and all audited short-cycle supports")
    cases = args.case if args.case is not None else range(len(catalogue))
    if args.axis_cube is not None and (args.case is None or len(args.case) != 1 or min(args.axis_cube, default=0) < 0):
        parser.error("Axis cubes require one chart and nonnegative indices")
    if args.fixed_axis and args.axis_cube is None:
        parser.error("Choosing a fixed axis requires --axis-cube")
    if args.nine_point_cuts and args.axis_cube is None:
        parser.error("Nine-point clauses require a fixed axis matching")
    if args.axis_pair_symmetry and (args.axis_cube is None or (args.ordered_chart and not args.affine_signs)):
        parser.error("Pair symmetry requires a fixed SAT axis matching with compatible order constraints")
    if args.checkpoint_dir is not None:
        args.checkpoint_dir.mkdir(parents=True, exist_ok=True)
    degree_three_digest = None
    three_cycle_support = bool(args.seed_cycles or args.closed_cycle_kernel)
    if args.degree_three_archive is not None:
        from grid_verify_windows_twenty import verify_degree_archive

        degree_three_digest = verify_degree_archive(args.degree_three_archive, 3, three_cycle_support=three_cycle_support)
    four_cycle_digest = None
    if args.four_cycle_archive is not None:
        from grid_verify_windows_twenty import verify_four_cycle_archive

        four_cycle_digest = verify_four_cycle_archive(args.four_cycle_archive, two_cycles=args.two_cycle_cuts)
    degree_one_digest = None
    if args.degree_one_archive is not None:
        from grid_verify_windows_twenty import verify_degree_archive

        degree_one_digest = verify_degree_archive(args.degree_one_archive, 1, three_cycle_support=three_cycle_support)
    seeds, digest = (), None
    if args.seed_cycles:
        degrees = tuple(degree for degree, digest in ((1, degree_one_digest), (3, degree_three_digest)) if digest)
        seeds, digest, samples = collect_cycle_seeds(args.seed_cycles, catalogue[args.case[0]], degrees,
                                                    bool(four_cycle_digest), args.two_cycle_cuts,
                                                    expand_thirds=args.cycle_third_options)
        print(f"Rebuilt {len(seeds)} shared cycle clauses from {samples} saved models ({digest})", file=sys.stderr, flush=True)
    seed_arguments = {}
    if seeds or args.closed_cycle_kernel:
        cycle_graph = catalogue[args.case[0]] if args.closed_cycle_kernel else None
        seed_arguments = dict(initializer=initialize_cycle_constraints, initargs=(seeds, digest, cycle_graph))
    tasks = []
    for i in cases:
        if args.axis_cube is not None:
            chart = catalogue[i]
            axis = chart["infinity_triple"][args.fixed_axis]
            cubes = set(args.axis_cube)
            by_cube = {index: pairs for index, pairs in enumerate(islice(matchings(chart, axis), max(cubes, default=-1) + 1))
                       if index in cubes}
        for cube in args.axis_cube if args.axis_cube is not None else (None,):
            graph = catalogue[i]
            fixed = []
            if cube is not None:
                pairs = by_cube.get(cube)
                if pairs is None:
                    parser.error(f"The axis matching catalogue has no case {cube}")
                group = {point: i for i, members in enumerate(graph.get("sorted_groups", ())) for point in members}
                stable = [pair for pair in pairs if pair[0] in group and group[pair[0]] == group.get(pair[1])]
                if args.axis_pair_symmetry:
                    graph = dict(graph, pair_swaps=interchangeable_pairs(graph, pairs))
                graph = dict(graph, sorted_groups=stable)
                if args.fixed_axis:
                    graph["fixed_axis"] = axis
                fixed = [tuple(sorted((*pair, axis))) for pair in pairs]
            tasks.append((i, cube, graph, fixed, args.ordered_chart, args.models, args.conflicts,
                          args.solver, args.exact, args.additive, args.quadratic_gaps, args.timeout, args.checkpoint_dir,
                          degree_three_digest, four_cycle_digest, degree_one_digest, args.two_cycle_cuts,
                          args.affine_signs, args.learn_affine, args.affine_signs and args.axis_pair_symmetry,
                          args.transport_affine, args.nine_point_cuts, args.incidence_first))
    with ProcessPoolExecutor(max_workers=args.jobs, **seed_arguments) as pool:
        for task in as_completed(pool.submit(solve_case, item) for item in tasks):
            print(json.dumps(task.result(), separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
