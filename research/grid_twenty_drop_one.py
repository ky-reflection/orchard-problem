"""Check whether a 59-line crossing pattern can become real by dropping one triple."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

import sympy as sp

from grid_direction_symmetry import cells_for
from grid_global import determinants
from grid_twenty_patterns import affine_grid


def apply_row(row, other, coefficient):
    for monomial, value in other.items():
        reduced = row.get(monomial, 0) + coefficient * value
        if reduced:
            row[monomial] = reduced
        else:
            row.pop(monomial, None)


def reduce_row(row, pivots):
    while row:
        leading = max(row)
        if leading not in pivots:
            return leading
        apply_row(row, pivots[leading], -row[leading])
    return None


def contradiction(groups, queries):
    pivots = {}
    for group in groups:
        for polynomial in group:
            row = polynomial.copy()
            leading = reduce_row(row, pivots)
            if leading is not None:
                if leading == (0, ()):
                    return dict(unit=True)
                divisor = row[leading]
                pivots[leading] = {monomial: coefficient / divisor for monomial, coefficient in row.items()}
    for axis, low, high, polynomial in queries:
        if reduce_row(polynomial.copy(), pivots) is None:
            return dict(axis=axis, equal_ranks=(low, high))
    return None


def poly_terms(expression, variables):
    polynomial = sp.Poly(expression, *variables, domain=sp.QQ)
    return {tuple(i for i, power in enumerate(exponents) for _ in range(power)): Fraction(coefficient)
            for exponents, coefficient in polynomial.terms()}


def graded(terms, lift=()):
    return {(len(monomial) + len(lift), tuple(sorted(lift + monomial))): coefficient
            for monomial, coefficient in terms.items()}


def check_case(task):
    support, order, pattern, rows, columns, triples = task
    cycles = tuple(map(int, support.split("+")))
    xrank = {value: rank for rank, value in enumerate(rows)}
    yrank = {value: rank for rank, value in enumerate(columns)}
    positions = [(xrank[i], yrank[j]) for i, j in cells_for(cycles)]
    axes = affine_grid(positions)
    x, y = axes
    variables = (*x[1:-1], *y[1:-1])
    all_determinants = determinants([(x[i], y[j]) for i, j in positions])
    lifts = [(), *((i,) for i in range(len(variables)))]
    selected = [poly_terms(all_determinants[tuple(triple)], variables) for triple in triples]
    groups = [[graded(terms, lift) for lift in lifts] for terms in selected]
    queries = [(axis, i, j, graded(poly_terms(coordinates[j] - coordinates[i], variables)))
               for axis, coordinates in enumerate(axes) for i, j in combinations(range(len(coordinates)), 2)]
    outputs = [dict(dropped=triple, obstruction=contradiction([*groups[:i], *groups[i+1:]], queries))
               for i, triple in enumerate(triples)]
    return dict(support=support, order=order, pattern=pattern, results=outputs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("audits", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    tasks = []
    for path in sorted(args.audits.glob("*/audit.json")):
        data = json.loads(path.read_text())
        for c in data["certificates"]:
            for i, pattern in enumerate(c.get("patterns", ())):
                triples = pattern["finite_triples"]
                if len(triples) != 41:
                    raise ValueError("Expected forty-one finite crossings")
                tasks.append((data["support"], c["order"], i, c["rows"], c["columns"], triples))
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for result in pool.map(check_case, tasks):
            print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
