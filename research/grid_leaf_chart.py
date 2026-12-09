"""Linear and polynomial obstructions in a chart with three degree-one points at infinity."""

from fractions import Fraction
from itertools import combinations

import sympy as sp

from grid_exact_span import span_witness
from grid_twenty_drop_one import apply_row, contradiction, graded


def coordinates(triples, axis, finite):
    groups = sorted(tuple(i for i in t if i != axis) for t in triples
                    if axis in t and set(t) - {axis} <= finite)
    if len(groups) != 8 or any(len(group) != 2 for group in groups):
        raise ValueError("The infinity point does not have eight finite pairs")
    degree = {i for group in groups for i in group}
    if len(degree) != 16:
        raise ValueError("The axis pairs must be disjoint")
    groups = sorted([*groups, tuple(finite - degree)])
    return {point: rank for rank, group in enumerate(groups) for point in group}


def affine_forms(coordinates, variables, substitution):
    expressions = [x.xreplace(substitution) for x in coordinates]
    if not variables:
        return [{(): Fraction(x)} if x else {} for x in expressions]
    coefficients, constants = sp.linear_eq_to_matrix(expressions, variables)
    forms = []
    for i, constant in enumerate(constants):
        form = {(j,): Fraction(coefficients[i, j]) for j in range(len(variables)) if coefficients[i, j]}
        if constant:
            form[()] = -Fraction(constant)
        forms.append(form)
    return forms


def difference(left, right):
    result = left.copy()
    apply_row(result, right, -1)
    return result


def determinant(a, b, c):
    first_x, first_y = (difference(v, u) for v, u in zip(b, a))
    last_x, last_y = (difference(v, u) for v, u in zip(c, a))
    result = {}
    for left, right, sign in ((first_x, last_y, 1), (first_y, last_x, -1)):
        for m, value in left.items():
            for n, multiplier in right.items():
                key = tuple(sorted(m + n))
                amount = result.get(key, 0) + sign * value * multiplier
                if amount:
                    result[key] = amount
                else:
                    result.pop(key, None)
    return result


def leaf_chart_obstruction(triples, infinity, vertices, polynomial=True, trace=False):
    finite = set(range(vertices)) - set(infinity)
    if len(finite) != 17 or tuple(sorted(infinity)) not in triples:
        raise ValueError("Expected a three-point line at infinity and seventeen finite points")
    xlabels, ylabels, diagonal_labels = (coordinates(triples, axis, finite) for axis in infinity)
    x = (sp.S.Zero, sp.S.One, *sp.symbols("x2:9"))
    y = (sp.S.Zero, *sp.symbols("y1:9"))
    variables = (*x[2:], *y[1:])
    points = {i: (x[xlabels[i]], y[ylabels[i]]) for i in finite}
    diagonals = {i: px - py for i, (px, py) in points.items()}
    equations = [diagonals[i] - diagonals[j] for i, j in combinations(sorted(finite), 2)
                 if diagonal_labels[i] == diagonal_labels[j]]
    assert len(equations) == 8
    solution = sp.linsolve(equations, variables)
    if solution == sp.EmptySet:
        return dict(stage="linear", inconsistent=True)
    substitution = dict(zip(variables, next(iter(solution))))
    free = sorted({s for value in substitution.values() for s in value.free_symbols}, key=str)
    xforms = affine_forms(x, free, substitution)
    yforms = affine_forms(y, free, substitution)
    projected = {i: (xforms[xlabels[i]], yforms[ylabels[i]]) for i in finite}

    requirements = [(axis, (i, j), difference(d[j], d[i]))
                    for axis, d in enumerate((xforms, yforms)) for i, j in combinations(range(9), 2)]
    representatives = {}
    for point in sorted(finite):
        representatives.setdefault(diagonal_labels[point], point)
    diagonal_forms = {i: difference(*projected[i]) for i in representatives.values()}
    requirements.extend((2, (i, j), difference(diagonal_forms[j], diagonal_forms[i]))
                        for i, j in combinations(representatives.values(), 2))
    for axis, pair, expression in requirements:
        if not expression:
            return dict(stage="linear", axis=axis, equal=pair)
    if not polynomial:
        return None

    finite_triples = [triple for triple in triples if set(triple) <= finite]
    polynomials = [determinant(*(projected[i] for i in triple)) for triple in finite_triples]
    if not free:
        return dict(stage="polynomial", unit=True) if any(polynomials) else None
    lifts = [(), *((i,) for i in range(len(free)))]
    groups = [[graded(terms, lift) for lift in lifts] for terms in polynomials]
    queries = [(axis, i, j, graded(expression)) for axis, (i, j), expression in requirements
               if any(len(monomial) for monomial in expression)]
    try:
        proof = span_witness([row for group in groups for row in group],
                             [{(0, ()): 1}, *(row for _, _, _, row in queries)])
    except ModuleNotFoundError as error:
        if error.name != "flint":
            raise
        reason = contradiction(groups, queries)
    else:
        reason = None
        if proof is not None:
            index, _, columns = proof
            if index == 0:
                reason = dict(unit=True)
            else:
                axis, i, j, _ = queries[index - 1]
                reason = dict(axis=axis, equal_ranks=(i, j))
            if trace:
                used = {finite_triples[column // len(lifts)] for column, coefficient in columns if coefficient}
                reason["used"] = sorted(used)
    return dict(stage="polynomial", **reason) if reason is not None else None
