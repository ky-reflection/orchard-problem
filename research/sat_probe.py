"""Try the four anchored chirotope cases using the published n=15 engine."""

import argparse
from dataclasses import replace
import json
from pathlib import Path
import sys
from time import perf_counter


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path, help="directory containing exist.py and chirosat.py")
    parser.add_argument("cycle", choices=("7", "2+5", "3+4", "2+2+3"))
    parser.add_argument("triples", type=int, choices=(41, 42))
    parser.add_argument("--pivot-length", type=int, help="anchor an ordinary-degree-zero point on this cycle")
    parser.add_argument("--timeout", type=float, default=45.0)
    args = parser.parse_args()
    sys.path.insert(0, str(args.reference.resolve()))

    from exist import build_existence_encoding, solve_pysat
    from pysat.card import CardEnc, EncType

    # The existing engine anchors point 0 on {0,1,2}, {0,3,4}, ...
    # The alternating cycles of the matchings at points 0 and 1 determine
    # their common orbit after points 0, 1 and 2 are fixed.
    match = []
    group_start = 3
    component_starts = {}
    for length in map(int, args.cycle.split("+")):
        component_starts.setdefault(length, group_start)
        for index in range(length):
            end = group_start + 2 * index + 1
            next_start = group_start + 2 * ((index + 1) % length)
            match.append(tuple(sorted((end, next_start))))
        group_start += 2 * length

    if args.pivot_length is not None and args.pivot_length not in component_starts:
        parser.error("the pivot length must occur in the cycle partition")

    started = perf_counter()
    encoding = build_existence_encoding(
        17, args.triples, lex=False, cube=((tuple(sorted(match)), ()),)
    )
    def minimum_triples(encoding, point, count):
        directions = [literal for triple, literal in encoding.block_variables.items() if point in triple]
        bound = CardEnc.atleast(
            lits=directions, bound=count, top_id=encoding.nvars, encoding=EncType.seqcounter
        )
        return replace(encoding, clauses=encoding.clauses + bound.clauses, nvars=bound.nv)

    encoding = minimum_triples(encoding, 2, 7)
    if args.pivot_length is not None:
        pivot = component_starts[args.pivot_length]
        encoding = minimum_triples(encoding, pivot, 8)
    result = solve_pysat(encoding, perf_counter() - started, args.timeout, False, False)
    result["cycle_partition"] = args.cycle
    result["min_triples_at_point_two"] = 7
    result["finite_pivot_cycle_length"] = args.pivot_length
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
