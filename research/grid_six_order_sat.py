"""Joint incidence and coordinate-order constraints for six-diagonal grids."""

import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from csv import DictReader
from itertools import combinations
import json
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

from grid_direction_symmetry import read_matching
from grid_real import cells_for


class Formula:
    def __init__(self, sizes):
        self.variables = IDPool()
        self.true = self.variables.id(("true",))
        self.clauses = [[self.true]]
        for axis, size in enumerate(sizes):
            for a, b, c in combinations(range(size), 3):
                ab, bc, ac = (self.less(axis, i, j) for i, j in ((a, b), (b, c), (a, c)))
                self.add(-ab, -bc, ac)
                self.add(ab, bc, -ac)

    def add(self, *clause):
        if self.true not in clause:
            self.clauses.append([lit for lit in clause if lit != -self.true])

    def less(self, axis, i, j):
        if i == j:
            return -self.true
        a, b = sorted((i, j))
        variable = self.variables.id(("order", axis, a, b))
        return variable if i < j else -variable

    def count(self, literals, bound, mode="equals", guard=None):
        encode = getattr(CardEnc, mode)
        clauses = encode(lits=literals, bound=bound, vpool=self.variables, encoding=EncType.seqcounter).clauses
        for clause in clauses:
            if guard is None:
                self.add(*clause)
            else:
                self.add(-guard, *clause)

    def xor(self, c, a, b):
        self.add(-a, -b, -c)
        self.add(a, b, -c)
        self.add(a, -b, c)
        self.add(-a, b, c)


def coordinate_labels(cycles, mates):
    cells = cells_for(cycles)
    leaders = [min(i, j) if j >= 0 else i for i, j in enumerate(mates)]
    index = {a: i for i, a in enumerate(sorted(set(leaders)))}
    return [(*cell, index[leaders[i]]) for i, cell in enumerate(cells)]


def problem(cycles, mates, with_orders=True):
    labels = coordinate_labels(cycles, mates)
    formula = Formula((7, 7, 8) if with_orders else ())
    saturation = [formula.variables.id(("saturated", i)) for i in range(14)]
    four = [formula.variables.id(("four", i)) for i in range(14)]
    comparisons = {}
    for i, j in combinations(range(14), 2):
        a, b, c = labels[i]
        u, v, w = labels[j]
        if with_orders:
            for left, right in ((i, j), (j, i)):
                x, y, d = labels[left]
                xx, yy, dd = labels[right]
                # At least one coordinate differs, so the premise gives a strict difference.
                formula.add(formula.less(0, xx, x), formula.less(1, y, yy), formula.less(2, d, dd))
        if a == u or b == v:
            formula.add(-saturation[i], -saturation[j])
        if a == u or b == v or c == w:
            continue
        if not with_orders:
            comparisons[i, j] = ()
            continue
        x = formula.less(0, a, u)
        y = formula.less(1, b, v)
        d = formula.less(2, c, w)
        slope = formula.variables.id(("slope", i, j))
        relative = formula.variables.id(("relative", i, j))
        formula.xor(slope, x, y)
        formula.xor(relative, x, d)
        comparisons[i, j] = slope, relative

    pair_triples = defaultdict(list)
    for points in combinations(range(14), 3):
        pairs = tuple(combinations(points, 2))
        if any(pair not in comparisons for pair in pairs):
            continue
        triple = formula.variables.id(("triple", *points))
        formula.add(-triple, *(-saturation[i] for i in points))
        for pair in pairs:
            pair_triples[pair].append(triple)
        for series in zip(*(comparisons[p] for p in pairs)):
            for left, right in zip(series, series[1:]):
                formula.add(-triple, -left, right)
                formula.add(-triple, left, -right)

    ordinary = [[] for _ in range(14)]
    leave = []
    for (a, b) in comparisons:
        edge = formula.variables.id(("ordinary", a, b))
        leave.append(edge)
        ordinary[a].append(edge)
        ordinary[b].append(edge)
        formula.count([edge, *pair_triples[a, b]], 1)
    formula.count(leave, 8)
    formula.count(saturation, 5, "atleast")
    formula.count(saturation, 6, "atmost")
    formula.count(four, 1, "atmost")
    for a, mate in enumerate(mates):
        at_infinity = int(mate < 0)
        if at_infinity:
            formula.add(-saturation[a])
        formula.add(-saturation[a], -four[a])
        for edge in ordinary[a]:
            formula.add(-saturation[a], -edge)
        formula.count(ordinary[a], 4 - at_infinity, guard=four[a])
        two = formula.variables.id(("two", a))
        formula.add(saturation[a], four[a], two)
        formula.count(ordinary[a], 2 - at_infinity, guard=two)
    return formula


def solve(orbit, cycles, mates, solver, budget):
    formula = problem(cycles, mates)
    with Solver(name=solver, bootstrap_with=formula.clauses) as backend:
        backend.conf_budget(budget)
        status = backend.solve_limited()
        return {"orbit": orbit, "status": {True: "model", False: "excluded", None: "budget"}[status],
                "variables": formula.variables.top, "clauses": len(formula.clauses),
                "conflicts": backend.accum_stats()["conflicts"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbits", type=Path)
    parser.add_argument("--orbit", type=int, action="append")
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--budget", type=int, default=5000)
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    selected = set(args.orbit or ())
    with args.orbits.open() as stream:
        tests = [(i, *read_matching(row)) for i, row in enumerate(DictReader(stream))
                 if row["eligible_42"] == "1" and (not selected or i in selected)]
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        pending = [pool.submit(solve, *test, args.solver, args.budget) for test in tests]
        for work in as_completed(pending):
            print(json.dumps(work.result(), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
