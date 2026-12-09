"""Exclude a fixed width-seven diagonal matching by rational polynomial elimination."""

import argparse
from collections import Counter
from itertools import combinations
import json

import sympy as sp

from grid_real import cells_for, pairings, project


CYCLES = (7,)
PIVOT = 0
MATES = (4, 12, 9, 7, 0, 11, 13, 3, 10, 2, 8, 5, 1, 6)


def normalized(expression, variables):
    polynomial = sp.Poly(expression, *variables, domain=sp.QQ)
    return polynomial.monic().as_expr() if polynomial else sp.S.Zero


def sturm_at_infinity(polynomial):
    sequence = [sp.Poly(term, polynomial.gen) for term in sp.sturm(polynomial)]
    signs = [int(sp.sign(term.LC())) for term in sequence]
    minus = [sign * (-1) ** term.degree() for sign, term in zip(signs, sequence)]
    return minus, signs


def exclude(matching, edges, variables, forbidden, order):
    equations = [edges[pair] for pair in matching]
    basis = sp.groebner(equations, *variables, domain=sp.QQ, order=order)
    if list(basis) == [1]:
        return "unit", None
    remainders = set(basis.reduce(f)[1] for f in forbidden)
    if 0 in remainders:
        return "forbidden_linear", None
    remainders.discard(1)
    product = sp.S.One
    for f in sorted(remainders, key=lambda expression: (sp.count_ops(expression), str(expression))):
        product = basis.reduce(sp.expand(product * f))[1]
        if product == 0:
            return "forbidden_product", None

    if not basis.is_zero_dimensional:
        raise ValueError(f"Unresolved positive-dimensional case {matching}")
    lex = basis if order == "lex" else basis.fglm("lex")
    t = variables[-1]
    univariate = next(sp.Poly(p, t) for p in lex if p.free_symbols == {t})
    residual = univariate
    if t in forbidden:
        while residual.eval(0) == 0:
            residual = residual.exquo(sp.Poly(t, t))
    if residual.count_roots() != 0:
        raise ValueError(f"Unresolved real roots in {matching}")
    minus, plus = sturm_at_infinity(residual)
    return "no_real_root", {
        "matching": matching,
        "univariate": str(univariate.as_expr()),
        "residual": str(residual.as_expr()),
        "sturm_minus_infinity": minus,
        "sturm_plus_infinity": plus,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", choices=("grevlex", "lex"), default="grevlex")
    args = parser.parse_args()
    cells = cells_for(CYCLES)
    points, excluded = project(cells, PIVOT, MATES)
    variables = sorted(set.union(*(v.free_symbols for point in points for v in point)), key=str)
    forbidden = {normalized(f, variables) for f in excluded} - {sp.S.One}
    ox, oy = cells[PIVOT]
    nodes = [i for i, (x, y) in enumerate(cells) if i != MATES[PIVOT] and x != ox and y != oy]
    edges = {}
    for a, b in combinations(nodes, 2):
        if MATES[a] != b and all(u != v for u, v in zip(cells[a], cells[b])):
            ax, ay = points[a]
            bx, by = points[b]
            edges[a, b] = normalized(ax * by - bx * ay, variables)

    counts = Counter()
    residuals = []
    for matching in pairings(nodes, edges):
        reason, residual = exclude(matching, edges, variables, forbidden, args.order)
        counts[reason] += 1
        if residual is not None:
            residuals.append(residual)
    print(json.dumps({
        "cycles": CYCLES,
        "pivot": PIVOT,
        "mates": MATES,
        "counts": counts,
        "residuals": residuals,
    }, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
