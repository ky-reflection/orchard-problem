"""Exclude grid orders whose three slope sectors need too many ordinary edges."""

import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from csv import DictReader
from functools import reduce
from itertools import combinations
import json
from pathlib import Path
from time import monotonic

import z3

from grid_direction_symmetry import read_matching
from grid_six_order_sat import coordinate_labels
from grid_six_projected_order import ProjectedOrder


def sector_constraints(solver, pairs, cells, mates, ordinary_degree_cap=None):
    sectors = {}
    for ab, signs in pairs.items():
        if any(sign is None for sign in signs):
            continue
        x, y, diagonal = signs
        falling = z3.Xor(x, y)
        steep = z3.Xor(x, diagonal)
        sectors[ab] = (falling, z3.Not(z3.Or(falling, steep)), steep)

    covering = defaultdict(list)
    for triple in combinations(range(len(mates)), 3):
        edges = list(combinations(triple, 2))
        if not all(edge in sectors for edge in edges):
            continue
        candidate = z3.Or(*(z3.And(*same) for same in zip(*(sectors[edge] for edge in edges))))
        for edge in edges:
            covering[edge].append(candidate)

    forced = []
    incident = defaultdict(list)
    parity_inputs = defaultdict(list)
    for edge, colors in sectors.items():
        ordinary = z3.Bool(f"sector_ordinary_{edge[0]}_{edge[1]}")
        solver.add(ordinary == z3.Not(z3.Or(*covering[edge])))
        forced.append(ordinary)
        for a in edge:
            incident[a].append(ordinary)
            for color, belongs in enumerate(colors):
                parity_inputs[a, color].append(z3.And(z3.Not(ordinary), belongs))

    odd = []
    eligible = []
    for a, mate in enumerate(mates):
        parities = []
        for color in range(3):
            parity = z3.Bool(f"sector_odd_{a}_{color}")
            solver.add(parity == reduce(z3.Xor, parity_inputs[a, color], z3.BoolVal(False)))
            parities.append(parity)
        odd.extend(parities)
        if ordinary_degree_cap is not None:
            solver.add(z3.PbLe([(edge, 1) for edge in (*incident[a], *parities)],
                               ordinary_degree_cap - int(mate < 0)))
        saturated = z3.Bool(f"sector_saturated_{a}")
        eligible.append(saturated)
        if mate < 0:
            solver.add(z3.Not(saturated))
        else:
            solver.add(z3.Implies(saturated, z3.Not(z3.Or(*incident[a], *parities))))
    solver.add(z3.PbLe([(f, 2) for f in forced] + [(p, 1) for p in odd], 22))
    solver.add(z3.AtLeast(*eligible, 2))
    for a, b in combinations(range(len(mates)), 2):
        if cells[a][0] == cells[b][0] or cells[a][1] == cells[b][1]:
            solver.add(z3.Or(z3.Not(eligible[a]), z3.Not(eligible[b])))


def check(index, cycles, mates, timeout, alternate, arithmetic):
    start = monotonic()
    solver = z3.SolverFor("QF_LRA")
    solver.set(timeout=timeout, **{"arith.solver": arithmetic})
    pivots = [a for a, mate in enumerate(mates) if mate >= 0]
    order = ProjectedOrder(solver, cycles, mates, pivots[-1] if alternate else pivots[0])
    sector_constraints(solver, order.pairs, coordinate_labels(cycles, mates), mates)
    verdict = solver.check()
    return dict(orbit=index, pivot=None, status=str(verdict), target=41, mode="sector_bound",
                seconds=round(monotonic() - start, 4))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbits", type=Path)
    parser.add_argument("--selection-file", type=Path)
    parser.add_argument("--timeout", type=int, default=1500)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--alternate-normalization", action="store_true")
    parser.add_argument("--arithmetic", type=int, choices=(2, 6), default=6)
    args = parser.parse_args()
    selected = set(map(int, args.selection_file.read_text().split())) if args.selection_file else None
    with args.orbits.open() as stream:
        cases = [(i, *read_matching(row)) for i, row in enumerate(DictReader(stream))
                 if selected is None or i in selected]
    if any(mates.count(-1) != 2 for _, _, mates in cases):
        parser.error("The sector bound is for the six-diagonal case")
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        runs = [pool.submit(check, *case, args.timeout, args.alternate_normalization, args.arithmetic)
                for case in cases]
        for run in as_completed(runs):
            print(json.dumps(run.result(), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
