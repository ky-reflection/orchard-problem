"""Test abstract six-diagonal witnesses against exact linear coordinate orders."""

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from csv import DictReader
import gzip
from itertools import combinations
import json
from pathlib import Path

import z3

from grid_direction_symmetry import read_matching
from grid_real import cells_for


def grid_constraints(solver, cycles, mates, alternate=False):
    cells = cells_for(cycles)
    xs = z3.Reals("x0 x1 x2 x3 x4 x5 x6")
    ys = z3.Reals("y0 y1 y2 y3 y4 y5 y6")
    points = [(xs[i], ys[j], xs[i] - ys[j]) for i, j in cells]
    if alternate:
        solver.add(xs[6] == 0, ys[6] == 0, xs[5] == -1)
    else:
        solver.add(xs[0] == 0, ys[0] == 0, xs[1] == 1)
    solver.add(z3.Distinct(*xs), z3.Distinct(*ys))
    solver.add(z3.Distinct(*(points[a][2] for a, b in enumerate(mates) if b < a)))
    for a, b in enumerate(mates):
        if a < b:
            solver.add(points[a][2] == points[b][2])
    return points


def triple_constraints(points, triple, midpoints=False):
    relations = [[], []]
    for a, b in combinations(triple, 2):
        x, y, diagonal = (p < q for p, q in zip(points[a], points[b]))
        relations[0].append(x == y)
        relations[1].append(x == diagonal)
    conditions = [first == second for items in relations for first, second in zip(items, items[1:])]
    if midpoints:
        for middle in triple:
            a, b = (v for v in triple if v != middle)
            ratios = [z3.If(x < y, 2 * m < x + y, 2 * m > x + y)
                      for x, y, m in zip(points[a], points[b], points[middle])]
            conditions.extend((ratios[0] == ratios[1], ratios[0] == ratios[2]))
    return conditions


class LinearOrderCheck:
    def __init__(self, cycles, mates, timeout):
        self.solver = z3.SolverFor("QF_LRA")
        self.solver.set(timeout=timeout)
        self.points = grid_constraints(self.solver, cycles, mates)
        self.variables = {}
        self.triples = {}

    def core(self, triples):
        for triple in triples:
            if triple in self.variables:
                continue
            variable = z3.Bool(f"t{len(self.variables)}")
            self.variables[triple] = variable
            self.triples[variable] = triple
            self.solver.add(z3.Implies(variable, z3.And(*triple_constraints(self.points, triple))))
        if self.solver.check(*(self.variables[t] for t in triples)) != z3.unsat:
            return None
        return sorted(self.triples[v] for v in self.solver.unsat_core())


def check(orbit, cycles, mates, triples, timeout, minimize=True):
    solver = z3.SolverFor("QF_LRA")
    solver.set(timeout=timeout)
    points = grid_constraints(solver, cycles, mates)
    assumptions = {}
    for index, triple in enumerate(triples):
        active = z3.Bool(f"t{index}")
        assumptions[active] = triple
        solver.add(z3.Implies(active, z3.And(*triple_constraints(points, triple))))
    status = solver.check(*assumptions)
    row = {"orbit": orbit, "status": str(status)}
    if status == z3.unsat:
        core = list(solver.unsat_core())
        last = z3.unsat
        i = 0
        while minimize and i < len(core) and last != z3.unknown:
            trial = core[:i] + core[i + 1:]
            last = solver.check(*trial)
            if last == z3.unsat:
                core = trial
            else:
                i += 1
        row["incompatible_triples"] = sorted(assumptions[literal] for literal in core)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbits", type=Path)
    parser.add_argument("witnesses", type=Path)
    parser.add_argument("--orbit", type=int, action="append")
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--timeout", type=int, default=1000, help="milliseconds per exact feasibility check")
    parser.add_argument("--no-minimize", action="store_true")
    args = parser.parse_args()
    selected = set(args.orbit or ())
    with args.orbits.open() as stream:
        rows = {i: read_matching(row) for i, row in enumerate(DictReader(stream)) if row["eligible_42"] == "1"}
    opener = gzip.open if args.witnesses.suffix == ".gz" else open
    tests = []
    with opener(args.witnesses, "rt") as stream:
        for witness in DictReader(stream):
            orbit = int(witness["orbit"])
            if selected and orbit not in selected:
                continue
            triples = [tuple(map(int, t.split("-"))) for t in witness["model_triples"].split("|")]
            tests.append((orbit, *rows[orbit], triples))
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        work = [pool.submit(check, *case, args.timeout, not args.no_minimize) for case in tests]
        for run in as_completed(work):
            print(json.dumps(run.result(), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
