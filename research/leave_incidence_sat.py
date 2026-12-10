"""Search for a triangle cover of an ordinary graph consistent with incidence theorems."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from contextlib import contextmanager
from itertools import combinations, permutations
import json
from math import comb
import os
from pathlib import Path
from time import perf_counter

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

from grid_incidence_obstructions import (
    conic_obstruction, eight_point_obstruction, excluded_leaf_chart, excluded_same_neighbor_charts,
    fano_plane, forcing_cubic, pascal_sides,
)
from grid_six_models import desargues_violations, pappus_violations


def symmetry_clauses(edges, variables, groups, pair_swaps=(), fixed=()):
    clauses = []
    next_id = len(variables)
    swaps = [((left, right),) for group in groups for left, right in zip(group, group[1:])]
    swaps.extend(pair_swaps)
    for transpositions in swaps:
        send = {a: b for left, right in transpositions for a, b in ((left, right), (right, left))}

        def image(points):
            return tuple(sorted(send.get(point, point) for point in points))

        if len(send) != 2 * len(transpositions) or {image(edge) for edge in edges} != edges:
            raise ValueError("The listed swaps must be disjoint and preserve the ordinary graph")
        if {image(triple) for triple in fixed} != set(fixed):
            raise ValueError("The listed swaps must preserve the fixed triples")
        prefix = []
        for triple, a in variables.items():
            b = variables[image(triple)]
            if a >= b:
                continue
            # Given equality on preceding positions, the first difference
            # must have a false and b true.
            clauses.append([*prefix, -a, b])
            next_id += 1
            same = next_id
            if prefix:
                clauses.append([-same, -prefix[0]])
            clauses.extend(([-same, -a, b], [-same, a, -b],
                            [*prefix, -a, -b, same], [*prefix, a, b, same]))
            prefix = [-same]
    return clauses


def leaf_chart_bound(graph):
    """Count eligible three-leaf charts and bound how many must occur at target 58."""
    if graph["vertices"] != 20 or len(graph["edges"]) != 16:
        return frozenset(), 0
    degrees = Counter(point for edge in graph["edges"] for point in edge)
    neighbors = {}
    for a, b in graph["edges"]:
        if degrees[a] == 1:
            neighbors[a] = b
        if degrees[b] == 1:
            neighbors[b] = a
    leaves = len(neighbors)
    paired = sum(neighbor in neighbors for neighbor in neighbors.values()) // 2
    sizes = Counter(neighbors.values())
    # Pairs on ordinary lines, triples with a repeated neighbor, and triples completed by a nonleaf.
    charged = paired + 3 * sum(comb(size, 2) for size in sizes.values())
    charged += sum((leaves - sizes[point]) // 2 for point, degree in degrees.items() if degree > 1)
    minimum = max(0, (comb(leaves, 2) - charged + 2) // 3)
    choices = frozenset(t for t in combinations(sorted(neighbors), 3) if len({neighbors[i] for i in t}) == 3)
    return choices, minimum


def ordered_chart_clauses(graph, variables, top_id):
    infinity = tuple(graph["infinity_triple"])
    finite = sorted(set(range(graph["vertices"])) - set(infinity))
    comparisons = {}
    for axis in range(3):
        for a, b in permutations(finite, 2):
            comparisons[axis, a, b] = top_id + len(comparisons) + 1
    clauses = []
    for axis, at_infinity in enumerate(infinity):
        for a, b in combinations(finite, 2):
            ab, ba = comparisons[axis, a, b], comparisons[axis, b, a]
            clauses.append([ab, ba])
            equal = variables.get(tuple(sorted((at_infinity, a, b))))
            if equal is None:
                clauses.append([-ab, -ba])
            else:
                clauses.extend(([-ab, -ba, equal], [-equal, ab], [-equal, ba]))
        for a, b, c in permutations(finite, 3):
            clauses.append([-comparisons[axis, a, b], -comparisons[axis, b, c], comparisons[axis, a, c]])

    # The three projections are x, y, z with x = y + z. A pair's
    # nondecreasing order in any two of these relations fixes the third.
    for a, b in permutations(finite, 2):
        x, y, z = (comparisons[axis, a, b] for axis in range(3))
        clauses.extend(([-y, -z, x], [-x, -comparisons[1, b, a], z], [-x, -comparisons[2, b, a], y]))

    for triple in combinations(finite, 3):
        if (line := variables.get(triple)) is None:
            continue
        for middle in triple:
            a, c = (point for point in triple if point != middle)
            left, right = comparisons[0, a, middle], comparisons[0, middle, c]
            # On a line which is not one of the three directions, the
            # middle point is the same in all three strict projections.
            for premise in ((-left, -right), (left, right)):
                for axis in (1, 2):
                    s, t = comparisons[axis, a, middle], comparisons[axis, middle, c]
                    clauses.extend(([-line, *premise, -s, t], [-line, *premise, s, -t]))

    neighbors = defaultdict(set)
    for a, b in graph["edges"]:
        neighbors[a].add(b)
        neighbors[b].add(a)
    used = set(infinity)
    for group in graph.get("sorted_groups", ()):
        if used.intersection(group) or len(group) != len(set(group)):
            raise ValueError("The ordered groups must be disjoint and finite")
        used.update(group)
        for a, b in zip(group, group[1:]):
            if neighbors[a] - {b} != neighbors[b] - {a}:
                raise ValueError("The listed swap does not preserve the ordinary graph")
            clauses.extend(([comparisons[0, a, b]], [-comparisons[0, b, a], comparisons[1, a, b]]))

    if len(neighbors[infinity[0]]) == len(neighbors[infinity[1]]) == 1:
        x_single, = neighbors[infinity[0]]
        y_single, = neighbors[infinity[1]]
        if x_single != y_single and x_single in finite and y_single in finite:
            # Negating both affine coordinates reverses all three orders.
            # The ordinary neighbors are fixed by the allowed relabelings.
            clauses.append([comparisons[0, x_single, y_single]])
    return clauses, comparisons


def initialize(graph, ordered_chart=False, fixed=()):
    n = graph["vertices"]
    edges = {tuple(edge) for edge in graph["edges"]}
    variables = {}
    cover = defaultdict(list)
    for triple in combinations(range(n), 3):
        pairs = tuple(combinations(triple, 2))
        if not edges.isdisjoint(pairs):
            continue
        variable = len(variables) + 1
        variables[triple] = variable
        for pair in pairs:
            cover[pair].append(variable)
    clauses = []
    for pair in combinations(range(n), 2):
        if pair in edges:
            continue
        options = cover[pair]
        clauses.append(options)
        clauses.extend([-a, -b] for a, b in combinations(options, 2))
    if not ordered_chart:
        required = [tuple(t) for t in fixed]
        if "infinity_triple" in graph:
            required.append(tuple(graph["infinity_triple"]))
        clauses.extend(symmetry_clauses(
            edges, variables, graph.get("sorted_groups", ()), graph.get("pair_swaps", ()), required,
        ))
    if "infinity_triple" in graph:
        clauses.append([variables[tuple(graph["infinity_triple"])]])
    choices, minimum = leaf_chart_bound(graph)
    if minimum:
        eligible = [v for t, v in variables.items() if t in choices]
        if len(eligible) < minimum:
            clauses.append([])
        else:
            highest = max((abs(lit) for clause in clauses for lit in clause), default=len(variables))
            clauses.extend(CardEnc.atleast(lits=eligible, bound=minimum, top_id=max(highest, len(variables)),
                                          encoding=EncType.seqcounter).clauses)
    if ordered_chart:
        highest = max((abs(lit) for clause in clauses for lit in clause), default=len(variables))
        order_clauses, _ = ordered_chart_clauses(graph, variables, highest)
        clauses.extend(order_clauses)
    return variables, clauses


def implications(third, triples):
    if (fano := fano_plane(third)) is not None:
        yield "fano", fano, (), None
    if (eight := eight_point_obstruction(third)) is not None:
        yield "eight_points", eight, (), None
    for (a, b, c), (x, y, z), (u, v, w), _ in pappus_violations(third, triples):
        premises = ((a, b, c), (x, y, z), (a, y, u), (b, x, u), (a, z, v), (c, x, v),
                    (b, z, w), (c, y, w))
        yield "pappus", premises, (), (u, v, w)
    for center, (a, b, c), (x, y, z), (u, v, w), _ in desargues_violations(third):
        premises = ((center, a, x), (center, b, y), (center, c, z), (a, b, u), (x, y, u),
                    (a, c, v), (x, z, v), (b, c, w), (y, z, w))
        yield "desargues", premises, ((a, b, c), (x, y, z)), (u, v, w)


def construction_clause(variables, proof):
    frame, extra, seed = proof["frame"], proof["extra"], proof["seed_pair"]
    required = set(proof.get("required", ()))
    forbidden = set(proof.get("forbidden", ()))
    forbidden.update(combinations(sorted((*frame, extra) if seed is None else frame), 3))
    if seed is not None:
        required.add(tuple(sorted((extra, *seed))))
    for point, first, second in proof["steps"]:
        required.update(tuple(sorted((point, *pair))) for pair in (first, second))
        if point == proof.get("zero_intersection"):
            break
    return [-variables[t] for t in sorted(required)] + [variables[t] for t in sorted(forbidden) if t in variables]


def conic_clause(variables, proof):
    required = {tuple(sorted(t)) for hexagon, intersections in proof["steps"]
                for t in (*pascal_sides(hexagon, intersections), intersections)}
    forbidden = set(combinations(proof["anchor"], 3))
    if "collinear" in proof:
        required.add(proof["collinear"])
    if "conclusion" in proof:
        hexagon, intersections = proof["conclusion"]
        required.update(tuple(sorted(t)) for t in pascal_sides(hexagon, intersections))
        forbidden.add(tuple(sorted(intersections)))
    return [-variables[t] for t in sorted(required)] + [variables[t] for t in sorted(forbidden) if t in variables]


def model_table(triples, variables, graph):
    vertices = graph["vertices"]
    if 3 * len(triples) != vertices * (vertices - 1) // 2 - len(graph["edges"]):
        raise ValueError("The model has the wrong number of triples")
    if "infinity_triple" in graph and tuple(graph["infinity_triple"]) not in triples:
        raise ValueError("The model omits its fixed triple at infinity")
    third = [[-1] * vertices for _ in range(vertices)]
    for triple in triples:
        if triple not in variables:
            raise ValueError("A model triple intersects the ordinary graph or uses invalid labels")
        a, b, c = triple
        for i, j, k in ((a, b, c), (a, c, b), (b, c, a)):
            if third[i][j] >= 0:
                raise ValueError("The model uses a pair more than once")
            third[i][j] = third[j][i] = k
    return third


def incidence_clauses(third, triples, variables, limit):
    clauses = {}
    for premises in excluded_same_neighbor_charts(third):
        clauses[tuple(sorted(-variables[t] for t in premises))] = "same_neighbor_chart"
        if len(clauses) == limit:
            return clauses
    for name, positive_premises, negative_premises, conclusion in implications(third, triples):
        clause = {-variables[tuple(sorted(t))] for t in positive_premises}
        conclusions = negative_premises if conclusion is None else (*negative_premises, conclusion)
        for triple in conclusions:
            if (variable := variables.get(tuple(sorted(triple)))) is not None:
                clause.add(variable)
        clauses.setdefault(tuple(sorted(clause)), name)
        if len(clauses) == limit:
            break
    return clauses


def model_cuts(triples, variables, graph, cuts_per_model, chart_test, chart_choices):
    third = model_table(triples, variables, graph)
    clauses = incidence_clauses(third, triples, variables, cuts_per_model)
    if clauses:
        return clauses

    def block(name, premises):
        return {tuple(sorted(-variables[t] for t in premises)): name}

    twenty = graph["vertices"] == 20 and len(triples) == 58
    if twenty:
        if (chart := excluded_leaf_chart(third)) is not None:
            (first, last), _ = chart
            return block("excluded_chart", (t for t in triples if first in t or last in t))
        if (conic := conic_obstruction(third, triples)) is not None:
            return {tuple(sorted(conic_clause(variables, conic))): "conic"}
        if (cubic := forcing_cubic(third, triples, no_four=True)) is not None:
            # For any fixed pair of exterior labels, the ordinary graph fixes the interior count.
            premises = {t for partitions in cubic["steps"] for partition in partitions for t in partition}
            premises.update(cubic.get("premises", ()))
            return block("cubic", premises)
    if chart_test:
        from grid_leaf_chart import leaf_chart_obstruction

        infinity = (tuple(graph["infinity_triple"]) if "infinity_triple" in graph
                    else next((t for t in triples if t in chart_choices), None))
        if infinity is None:
            raise ValueError("The model has no qualifying three-leaf chart")
        reason = leaf_chart_obstruction(triples, infinity, graph["vertices"],
                                        chart_test == "polynomial", trace=True)
        if reason is not None:
            selected = set(triples)
            if reason["stage"] == "linear" or "used" in reason:
                selected = {t for t in triples if not set(infinity).isdisjoint(t)}
                selected.update(reason.get("used", ()))
            return block(reason["stage"], selected)
    if twenty:
        from grid_projective_construction import polynomial_obstruction

        allow_plane = tuple(graph.get("degrees", ())) == (7, 7)
        proof = polynomial_obstruction(triples, graph["vertices"], allow_plane)
        if proof is not None:
            return {tuple(sorted(construction_clause(variables, proof))): "construction"}
    return clauses


@contextmanager
def checkpoint(path, metadata):
    if path is None:
        yield None, ()
        return

    header = (json.dumps(metadata, sort_keys=True, separators=(",", ":")) + "\n").encode()
    with path.open("a+b") as stream:
        if os.name == "nt":
            import msvcrt

            stream.seek(0)
            msvcrt.locking(stream.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            import fcntl

            fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
        stream.seek(0)
        content = stream.read()
        complete = content.rfind(b"\n") + 1
        if complete != len(content):
            stream.truncate(complete)
        if complete:
            previous_header, *records = content[:complete].splitlines(keepends=True)
            if previous_header != header:
                raise ValueError(f"Checkpoint does not match this graph and cut configuration: {path}")
            yield stream, records
        else:
            stream.write(header)
            stream.flush()
            yield stream, ()


def run_case(task):
    index, graph, solver_name, model_limit, conflict_limit, cuts_per_model, chart_test, checkpoint_dir, ordered_chart = task
    variables, clauses = initialize(graph, ordered_chart)
    chart_choices, _ = leaf_chart_bound(graph)
    cuts = Counter()
    accepted = set()
    start = perf_counter()

    def apply(solver, triples, derived):
        positive = {variables[t] for t in triples}
        for clause, name in derived.items():
            if any((lit > 0) == (abs(lit) in positive) for lit in clause):
                raise ArithmeticError(f"A {name} cut does not reject its model")
            if clause not in accepted:
                solver.add_clause(list(clause))
                accepted.add(clause)
                cuts[name] += 1

    path = checkpoint_dir / f"case-{index:04}.jsonl" if checkpoint_dir is not None else None
    metadata = dict(version=1, graph=graph, chart_test=chart_test, cuts_per_model=cuts_per_model)
    if ordered_chart:
        metadata["ordered_chart"] = True
    with checkpoint(path, metadata) as (stream, records), Solver(name=solver_name, bootstrap_with=clauses) as solver:
        for record in records:
            triples = tuple(map(tuple, json.loads(record)))
            derived = model_cuts(triples, variables, graph, cuts_per_model, chart_test, chart_choices)
            if not derived:
                raise ValueError(f"A checkpoint model has no reproducible geometric cut: {path}")
            apply(solver, triples, derived)
        replayed = len(records)
        models = replayed
        verdict = "model_budget"
        while models < model_limit:
            solver.conf_budget(conflict_limit)
            status = solver.solve_limited()
            if status is not True:
                verdict = "budget" if status is None else "excluded"
                break
            positive = {v for v in solver.get_model() if v > 0}
            triples = tuple(t for t, v in variables.items() if v in positive)
            derived = model_cuts(triples, variables, graph, cuts_per_model, chart_test, chart_choices)
            models += 1
            if not derived:
                return dict(index=index, status="incidence_candidate", models=models, replayed=replayed,
                            cuts=cuts, seconds=perf_counter()-start, triples=triples)
            apply(solver, triples, derived)
            if stream is not None:
                stream.write((json.dumps(triples, separators=(",", ":")) + "\n").encode())
                stream.flush()
    return dict(index=index, status=verdict, models=models, replayed=replayed,
                cuts=cuts, seconds=perf_counter()-start)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graphs", type=Path)
    parser.add_argument("--case", type=int, action="append")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--models", type=int, default=1000)
    parser.add_argument("--conflicts", type=int, default=20000)
    parser.add_argument("--cuts", type=int, default=256)
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--chart-test", choices=("linear", "polynomial"),
                        help="exclude models with an exact obstruction in a three-leaf chart")
    parser.add_argument("--ordered-chart", action="store_true",
                        help="require consistent coordinate orders for a fixed triple at infinity")
    parser.add_argument("--checkpoint-dir", type=Path,
                        help="replay saved geometric exclusions and keep new ones in a per-case file")
    args = parser.parse_args()
    graphs = json.loads(args.graphs.read_text())["graphs"]
    selected = args.case if args.case is not None else range(len(graphs))
    if args.checkpoint_dir is not None:
        args.checkpoint_dir.mkdir(parents=True, exist_ok=True)
    tasks = [(i, graphs[i], args.solver, args.models, args.conflicts, args.cuts, args.chart_test,
              args.checkpoint_dir, args.ordered_chart)
             for i in selected]
    if args.chart_test and any("infinity_triple" not in item[1] and not leaf_chart_bound(item[1])[1]
                               for item in tasks):
        parser.error("each selected graph needs a fixed infinity triple or a positive three-leaf chart bound")
    if args.ordered_chart and any("infinity_triple" not in item[1] for item in tasks):
        parser.error("each selected graph needs a fixed infinity triple for its coordinate orders")
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for task in as_completed(pool.submit(run_case, parameters) for parameters in tasks):
            print(json.dumps(task.result()), flush=True)


if __name__ == "__main__":
    main()
