"""Check whether the three projected orders can share affine coordinates."""

import argparse
from collections import defaultdict
from fractions import Fraction
import json
from math import lcm
from pathlib import Path

from pysat.solvers import Solver
import z3

from leave_incidence_sat import initialize, ordered_chart_clauses


def formula(graph, fixed):
    if fixed:
        # A fixed incidence list already fixes the point labels.
        graph = dict(graph, sorted_groups=[])
    variables, clauses = initialize(dict(graph, sorted_groups=[]))
    highest = max(abs(lit) for clause in clauses for lit in clause)
    order_clauses, comparisons = ordered_chart_clauses(graph, variables, highest)
    return variables, clauses + order_clauses, comparisons


def projection_rows(comparisons):
    for axis, a, b, weak, weight in comparisons:
        sense = 1 if weak else -1
        component = 1 if axis == 1 else 0
        row = {(component, a): -sense, (component, b): sense}
        if axis == 2:
            row[1, a] = sense
            row[1, b] = -sense
        yield row, weight, not weak


def verify_conflict(records):
    coefficients = defaultdict(int)
    has_strict = False
    for axis, a, b, weak, weight in records:
        if axis not in (0, 1, 2) or a == b or type(weak) is not bool or type(weight) is not int or weight <= 0:
            raise ValueError("Invalid projection inequality")
    for row, weight, strict in projection_rows(records):
        has_strict |= strict
        for coordinate, value in row.items():
            coefficients[coordinate] += weight * value
    if not has_strict or any(coefficients.values()):
        raise ValueError("The weighted projection inequalities do not sum to zero with a strict term")


def rational_conflict(terms):
    rows = list(projection_rows([(*term, 1) for term in terms]))
    weights = [z3.Real(f"weight_{i}") for i in range(len(terms))]
    by_coordinate = defaultdict(list)
    for (row, _, _), weight in zip(rows, weights):
        for coordinate, value in row.items():
            by_coordinate[coordinate].append(value * weight)
    solver = z3.SolverFor("QF_LRA")
    solver.add(*(w >= 0 for w in weights), z3.Sum([w for w, (_, _, strict) in zip(weights, rows) if strict]) == 1)
    solver.add(*(z3.Sum(components) == 0 for components in by_coordinate.values()))
    if solver.check() != z3.sat:
        raise ArithmeticError("A linear conflict has no rational certificate")
    model = solver.model()
    values = [model.eval(w).as_fraction() for w in weights]
    scale = lcm(*(v.denominator for v in values))
    record = [(*term, int(value * scale)) for term, value in zip(terms, values) if value]
    verify_conflict(record)
    return record


def actual_projections(comparisons):
    labels = sorted({a for _, a, _ in comparisons})
    coordinates = {i: (z3.Real(f"x_{i}"), z3.Real(f"y_{i}")) for i in labels}
    projections = {i: (x, y, x - y) for i, (x, y) in coordinates.items()}
    booleans = {v: z3.Bool(f"b_{v}") for v in comparisons.values()}
    equations = [booleans[v] == (projections[a][axis] <= projections[b][axis])
                 for (axis, a, b), v in comparisons.items()]
    return coordinates, booleans, equations


def read_points(coordinates, model):
    return {i: [str(model.eval(t, model_completion=True).as_fraction()) for t in xy] for i, xy in coordinates.items()}


def verify_points(graph, triples, points):
    infinity = graph["infinity_triple"]
    coordinates = {int(i): tuple(map(Fraction, xy)) for i, xy in points.items()}
    if set(coordinates) != set(range(graph["vertices"])) - set(infinity):
        raise ValueError("The coordinates use the wrong finite labels")
    if len(set(coordinates.values())) != len(coordinates):
        raise ValueError("The coordinates identify two finite points")
    triples = set(map(tuple, triples))
    projections = []
    for axis, at_infinity in enumerate(infinity):
        projected = {i: (x, y, x - y)[axis] for i, (x, y) in coordinates.items()}
        projections.append(projected)
        for a in coordinates:
            for b in coordinates:
                if a < b and ((projected[a] == projected[b]) != (tuple(sorted((a, b, at_infinity))) in triples)):
                    raise ValueError("An affine coordinate does not agree with the matching at infinity")
    for triple in triples:
        if set(triple).issubset(coordinates):
            middles = {sorted(triple, key=axis.__getitem__)[1] for axis in projections}
            if len(middles) != 1:
                raise ValueError("A finite triple has inconsistent projected betweenness")


def smt(graph, fixed, timeout):
    variables, clauses, comparisons = formula(graph, fixed)
    coordinates, booleans, equations = actual_projections(comparisons)
    max_var = max(abs(lit) for clause in clauses for lit in clause)
    booleans = {**{v: z3.Bool(f"b_{v}") for v in range(1, max_var + 1)}, **booleans}
    literals = {**booleans, **{-v: z3.Not(b) for v, b in booleans.items()}}
    solver = z3.SolverFor("QF_LRA")
    solver.set(timeout=timeout)
    solver.add(*equations, *(z3.Or(*(literals[i] for i in c)) for c in clauses))
    solver.add(*(booleans[variables[tuple(t)]] for t in fixed))
    result = solver.check()
    outcome = {"status": str(result)}
    if result == z3.sat:
        model = solver.model()
        triples = [t for t, v in variables.items() if z3.is_true(model.eval(booleans[v]))]
        points = read_points(coordinates, model)
        verify_points(graph, triples, points)
        outcome.update(triples=triples, points=points)
    if result == z3.unknown:
        outcome["reason"] = solver.reason_unknown()
    return outcome


def refine(graph, fixed, models, conflicts):
    variables, clauses, comparisons = formula(graph, fixed)
    coordinates, booleans, equations = actual_projections(comparisons)
    theory = z3.SolverFor("QF_LRA")
    theory.add(*equations)
    literals = {**booleans, **{-v: z3.Not(b) for v, b in booleans.items()}}
    from_assumption = {b.get_id(): lit for lit, b in literals.items()}
    by_variable = {v: pair for pair, v in comparisons.items()}
    certificates = []
    with Solver(name="cadical195", bootstrap_with=clauses) as solver:
        solver.append_formula([[variables[tuple(t)]] for t in fixed])
        for _ in range(models):
            solver.conf_budget(conflicts)
            result = solver.solve_limited()
            if result is not True:
                return dict(status="unsat" if result is False else "budget", certificates=certificates)
            positive = {v for v in solver.get_model() if v > 0}
            assignment = [v if v in positive else -v for v in booleans]
            result = theory.check(*(literals[lit] for lit in assignment))
            if result == z3.sat:
                triples = [t for t, v in variables.items() if v in positive]
                points = read_points(coordinates, theory.model())
                verify_points(graph, triples, points)
                return dict(status="sat", certificates=certificates, triples=triples, points=points)
            if result != z3.unsat:
                raise ArithmeticError(f"The projection theory returned {result}")
            core = [from_assumption[b.get_id()] for b in theory.unsat_core()]
            proof = rational_conflict([(*by_variable[abs(lit)], lit > 0) for lit in core])
            certificates.append(proof)
            solver.add_clause([(-1 if weak else 1) * comparisons[axis, a, b] for axis, a, b, weak, _ in proof])
    return dict(status="model_budget", certificates=certificates)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("charts", type=Path)
    parser.add_argument("--case", type=int, required=True)
    parser.add_argument("--fixed", type=Path, help="JSON records of incidence triples, one per line")
    parser.add_argument("--method", choices=("smt", "refine"), default="refine")
    parser.add_argument("--timeout", type=int, default=20000, help="SMT milliseconds per instance")
    parser.add_argument("--conflicts", type=int, default=150000)
    parser.add_argument("--models", type=int, default=500)
    args = parser.parse_args()
    graph = json.loads(args.charts.read_text())["graphs"][args.case]
    source = [json.loads(line) for line in args.fixed.read_text().splitlines()] if args.fixed else [{}]
    for index, record in enumerate(source):
        if args.fixed and "triples" not in record:
            continue
        fixed = record.get("triples", [])
        if args.method == "smt":
            response = smt(graph, fixed, args.timeout)
        else:
            response = refine(graph, fixed, args.models, args.conflicts)
        print(json.dumps(dict(index=index, **response), separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
