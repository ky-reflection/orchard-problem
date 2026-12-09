"""Learn exact linear-order contradictions while enumerating incidences."""

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from csv import DictReader
import gzip
import json
from pathlib import Path
from time import monotonic

from pysat.solvers import Solver
import z3

from grid_direction_symmetry import read_matching
from grid_six_linear_order import grid_constraints, triple_constraints
from grid_six_order_sat import problem


def test(orbit, cycles, mates, seed, solver_name, seconds, max_models):
    formula = problem(cycles, mates, with_orders=False)
    deadline = monotonic() + seconds
    linear = z3.SolverFor("QF_LRA")
    points = grid_constraints(linear, cycles, mates)
    variables = {}
    names = {}
    for number in range(1, formula.variables.top + 1):
        label = formula.variables.obj(number)
        if label is not None and label[0] == "triple":
            triple = label[1:]
            variable = z3.Bool(f"t{number}")
            variables[number] = variable
            names[variable] = triple
            linear.add(z3.Implies(variable, z3.And(*triple_constraints(points, triple))))

    learned = []
    with Solver(name=solver_name, bootstrap_with=formula.clauses) as incidence:
        offered = [formula.variables.id(("triple", *t)) for t in seed] if seed else []
        for _ in range(max_models):
            remaining = deadline - monotonic()
            if remaining <= 0:
                return {"orbit": orbit, "status": "time", "cuts": learned}
            if not offered:
                incidence.conf_budget(5000)
                verdict = incidence.solve_limited()
                if verdict is None:
                    continue
                if not verdict:
                    return {"orbit": orbit, "status": "excluded", "cuts": learned}
                offered = [v for v in incidence.get_model() if v in variables]
            linear.set(timeout=max(1, min(2500, int(1000 * remaining))))
            feasible = linear.check(*(variables[v] for v in offered))
            if feasible != z3.unsat:
                return {"orbit": orbit, "status": "order_model" if feasible == z3.sat else "unknown",
                        "cuts": learned}
            core = sorted(names[v] for v in linear.unsat_core())
            incidence.add_clause([-formula.variables.id(("triple", *t)) for t in core])
            learned.append(core)
            offered = []
    return {"orbit": orbit, "status": "models", "cuts": learned}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbits", type=Path)
    parser.add_argument("witnesses", type=Path)
    parser.add_argument("--orbit", type=int, action="append")
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--seconds", type=float, default=20)
    parser.add_argument("--models", type=int, default=1000)
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    selected = set(args.orbit or ())
    with args.orbits.open() as stream:
        rows = {i: read_matching(row) for i, row in enumerate(DictReader(stream)) if row["eligible_42"] == "1"}
    opener = gzip.open if args.witnesses.suffix == ".gz" else open
    with opener(args.witnesses, "rt") as stream:
        tests = [(i, *rows[i], [tuple(map(int, s.split("-"))) for s in row["model_triples"].split("|")])
                 for row in DictReader(stream) if (i := int(row["orbit"])) in rows and (not selected or i in selected)]
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(test, *row, args.solver, args.seconds, args.models) for row in tests]
        for future in as_completed(futures):
            print(json.dumps(future.result(), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
