"""Certify that a determinant has constant nonzero sign in an order chamber."""

from functools import reduce
from itertools import combinations
from math import gcd, lcm

from flint import fmpz_mat
import sympy as sp


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def difference(a, b):
    return tuple(x - y for x, y in zip(a, b))


def integer_form(form):
    divisor = reduce(gcd, form, 0)
    return tuple(c // divisor for c in form) if divisor else form


def extreme_rays(rows):
    dimension = len(rows[0])
    if fmpz_mat(rows).rank() != dimension:
        raise ValueError("The order inequalities must define a pointed cone")
    rays = set()
    for active in combinations(rows, dimension - 1):
        cofactors = tuple(int(fmpz_mat([row[:i] + row[i + 1:] for row in active]).det())
                          * (-1 if i % 2 else 1) for i in range(dimension))
        divisor = reduce(gcd, cofactors, 0)
        if not divisor:
            continue
        ray = tuple(c // divisor for c in cofactors)
        products = [dot(row, ray) for row in rows]
        if min(products) >= 0:
            rays.add(ray)
        elif max(products) <= 0:
            rays.add(tuple(-c for c in ray))
    return sorted(rays)


def order_forms(coordinates):
    space = sorted(set().union(*(c.free_symbols for p in coordinates for c in p)), key=str)
    origin = dict.fromkeys(space, 0)

    def form(expression):
        expression = sp.expand(expression)
        return tuple(expression.coeff(v) for v in space) + (expression.subs(origin),)

    points = [tuple(form(f) for f in (x, y, x - y)) for x, y in coordinates]
    # Clear denominators with one common factor so determinants keep their sign.
    scale = lcm(*(int(c.q) for point in points for axis in point for c in axis))
    return [tuple(tuple(int(c * scale) for c in axis) for axis in point) for point in points]


def impossible_triples(points, ranks, triples):
    rows = sorted({integer_form(difference(points[b][axis], points[a][axis]))
                   for axis, order in enumerate(ranks) for a, b in zip(order, order[1:])})
    rays = extreme_rays(rows)
    if any(not any(dot(row, ray) > 0 for ray in rays) for row in rows):
        return None
    samples = rays + [tuple(x + y for x, y in zip(a, b)) for a, b in combinations(rays, 2)]
    positions = [tuple((dot(x, ray), dot(y, ray)) for x, y, _ in points) for ray in samples]

    def determinant(positions, triple):
        (ax, ay), (bx, by), (cx, cy) = (positions[p] for p in triple)
        return (bx - ax) * (cy - ay) - (cx - ax) * (by - ay)

    rejected = []
    for triple in triples:
        values = [determinant(sample, triple) for sample in positions]
        diagonal = values[:len(rays)]
        polarization = (value - diagonal[a] - diagonal[b] for value, (a, b) in
                        zip(values[len(rays):], combinations(range(len(rays)), 2)))
        coefficients = [*diagonal, *polarization]
        if min(coefficients) >= 0 < max(coefficients) or min(coefficients) < 0 >= max(coefficients):
            rejected.append(triple)
    return rejected
