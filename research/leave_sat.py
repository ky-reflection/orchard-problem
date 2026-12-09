"""Test high-density orchard configurations one ordinary-line graph at a time."""

import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
import json
import multiprocessing
from pathlib import Path
import sys
from time import perf_counter


def constraints(base, edges, active, infinity_edge=None, sorted_groups=()):
    from chirosat import ordered_base

    choices = defaultdict(list)
    known = []
    for triple in base.triples:
        nz = base.nonzero_variables[triple]
        pairs = tuple(combinations(triple, 2))
        if any(pair in edges for pair in pairs):
            known.append([nz])
        else:
            for pair in pairs:
                choices[pair].append(nz)

    for pair in combinations(range(base.v), 2):
        if pair in edges:
            continue
        options = choices[pair]
        known.append([-literal for literal in options])
        known.extend([left, right] for left, right in combinations(options, 2))

    # The line ab can be sent to infinity. Choose homogeneous representatives
    # for a,b and the finite points to make all chirotope values (a,b,i)
    # positive. Relabel the isolated vertices in nondecreasing x-coordinate.
    a, b = min(edges) if infinity_edge is None else infinity_edge
    if tuple(sorted((a, b))) not in edges:
        raise ValueError("The two points at infinity must be an ordinary pair")
    for i in range(base.v):
        if i not in (a, b):
            triple, sign = ordered_base((a, b, i))
            known.append([base.var(triple, sign)])
    for group in (range(active, base.v), *sorted_groups):
        for i, j in combinations(group, 2):
            triple, sign = ordered_base((a, i, j))
            known.append([-base.var(triple, -sign)])
    return known


def run_case(item):
    from chirosat import Encoding, PTS, verify_witness
    from pysat.solvers import Cadical195

    index, graph = item
    edges = {tuple(edge) for edge in graph["edges"]}
    extra = constraints(BASE, edges, graph["vertices"], graph.get("infinity_edge"), graph.get("sorted_groups", ()))
    started = perf_counter()
    with Cadical195(bootstrap_with=BASE.clauses) as solver:
        solver.append_formula(extra)
        solver.conf_budget(BUDGET)
        result = solver.solve_limited()
        record = {
            "index": index,
            "vertices": graph["vertices"],
            "clauses": len(BASE.clauses) + len(extra),
            "seconds": round(perf_counter() - started, 4),
            "status": "OPEN" if result is None else "SAT" if result else "UNSAT",
            "stats": solver.accum_stats(),
        }
        if result:
            positive = {literal for literal in solver.get_model() if literal > 0}
            witness = "".join(
                "+" if BASE.var(triple, 1) in positive else "-" if BASE.var(triple, -1) in positive else "0"
                for triple in BASE.triples
            )
            blocks = tuple(triple for triple, sign in zip(BASE.triples, witness) if sign == "0")
            used = [pair for block in blocks for pair in combinations(block, 2)]
            assert len(set(used)) == len(used) and set(used).isdisjoint(edges)
            assert len(used) + len(edges) == BASE.v * (BASE.v - 1) // 2
            checked = Encoding(PTS(BASE.v, blocks), BASE.triples, BASE.index, [], BASE.gp_relations, (0, 0, 0, 0))
            verify_witness(checked, witness)
            record.update(blocks=blocks, chirotope=witness)
        return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path, help="directory containing chirosat.py")
    parser.add_argument("graphs", type=Path)
    parser.add_argument("--points", type=int, default=17)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--conflicts", type=int, default=50000)
    parser.add_argument("--case", type=int, action="append", help="test only the chosen catalog index")
    args = parser.parse_args()
    sys.path.insert(0, str(args.reference.resolve()))
    from chirosat import build_base_encoding

    global BASE, BUDGET
    BASE = build_base_encoding(args.points)
    BUDGET = args.conflicts
    with args.graphs.open() as stream:
        graphs = list(enumerate(json.load(stream)["graphs"]))
    if args.case is not None:
        graphs = [graphs[index] for index in args.case]
    context = multiprocessing.get_context("fork")
    with ProcessPoolExecutor(max_workers=args.jobs, mp_context=context) as pool:
        for record in pool.map(run_case, graphs):
            print(json.dumps(record), flush=True)


if __name__ == "__main__":
    main()
