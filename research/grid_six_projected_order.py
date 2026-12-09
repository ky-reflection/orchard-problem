"""Eliminate diagonal equalities and reuse equivalent coordinate comparisons."""

from itertools import combinations

import sympy as sp
import z3

from grid_real import cells_for, project
from grid_six_order_sat import coordinate_labels


class ProjectedOrder:
    def __init__(self, solver, cycles, mates, pivot, linear_determinants=False):
        coordinates, _ = project(cells_for(cycles), pivot, mates)
        self.variables = sorted(set().union(*(c.free_symbols for p in coordinates for c in p)), key=str)
        self.reals = [z3.Real(f"u{i}") for i in range(len(self.variables))]
        self.solver = solver
        self.signs = {}
        self.midpoint_forms = {}
        self.forms = [tuple(self.coefficients(f) for f in (x, y, x - y)) for x, y in coordinates]
        self.points = [tuple(self.linear(f) for f in point) for point in self.forms]
        self.polynomial_points = None
        if linear_determinants:
            from flint import fmpq, fmpq_mpoly_ctx

            context = fmpq_mpoly_ctx.get(tuple(f"v{i}" for i in range(len(self.variables))))
            gens = context.gens()
            dimension = len(gens)
            self.affine_monomials = [
                (0,) * i + (1,) + (0,) * (dimension - i - 1) for i in range(dimension)
            ] + [(0,) * dimension]
            self.polynomial_points = [
                tuple(sum((fmpq(str(c)) * v for c, v in zip(form, gens) if c),
                          context.constant(fmpq(str(form[-1]))))
                      for form in point[:2])
                for point in self.forms
            ]
        labels = coordinate_labels(cycles, mates)
        self.pairs = {}
        for a, b in combinations(range(14), 2):
            signs = []
            ax, ay = coordinates[a]
            bx, by = coordinates[b]
            for axis, (left, right) in enumerate(zip((ax, ay, ax - ay), (bx, by, bx - by))):
                if labels[a][axis] != labels[b][axis]:
                    signs.append(self.positive(self.coefficients(right - left)))
                else:
                    signs.append(None)
            self.pairs[a, b] = signs

    def coefficients(self, expression):
        expression = sp.expand(expression)
        return tuple(expression.coeff(v) for v in self.variables) + (expression.subs(dict.fromkeys(self.variables, 0)),)

    def linear(self, coefficients):
        return z3.Sum(*(z3.RealVal(str(c)) * v for c, v in zip(coefficients, self.reals) if c),
                      z3.RealVal(str(coefficients[-1])))

    def positive(self, coefficients):
        if not any(coefficients[:-1]):
            if not coefficients[-1]:
                raise ValueError("A pair of distinct coordinate labels collapsed")
            return z3.BoolVal(bool(coefficients[-1] > 0))
        scale = next(c for c in coefficients if c)
        canonical = tuple(c / scale for c in coefficients)
        if canonical not in self.signs:
            sign = z3.Bool(f"d{len(self.signs)}")
            expression = self.linear(canonical)
            self.solver.add(z3.Or(expression > 0, expression < 0), sign == (expression > 0))
            self.signs[canonical] = sign
        sign = self.signs[canonical]
        return z3.Not(sign) if scale < 0 else sign

    def midpoint_test(self, a, m, b, axis):
        coefficients = tuple(2 * fm - fa - fb for fa, fm, fb in
                             zip(self.forms[a][axis], self.forms[m][axis], self.forms[b][axis]))
        scale = next((c for c in coefficients if c), 0)
        if not scale:
            return z3.BoolVal(False)
        canonical = tuple(c / scale for c in coefficients)
        if canonical not in self.midpoint_forms:
            self.midpoint_forms[canonical] = self.linear(canonical)
        difference = self.midpoint_forms[canonical]
        ascending = self.pairs[a, b][axis]
        before, after = difference < 0, difference > 0
        return z3.If(ascending, before, after) if scale > 0 else z3.If(ascending, after, before)

    def linear_determinant(self, triple):
        (ax, ay), (bx, by), (cx, cy) = (self.polynomial_points[p] for p in triple)
        determinant = (bx - ax) * (cy - ay) - (cx - ax) * (by - ay)
        if not determinant:
            return None
        constant, factors = determinant.factor()
        if any(factor.total_degree() != 1 for factor, _ in factors):
            return None
        reconstructed = constant
        zeros = []
        for factor, power in factors:
            reconstructed *= factor**power
            coefficients = tuple(sp.Rational(str(factor[m])) for m in self.affine_monomials)
            zeros.append(self.linear(coefficients) == 0)
        if reconstructed != determinant:
            raise ArithmeticError("Linear factors did not reconstruct the determinant")
        return z3.Or(*zeros)

    def constraints(self, triple, midpoints):
        pairs = [self.pairs[p] for p in combinations(triple, 2)]
        column = [x == y for x, y, _ in pairs]
        diagonal = [x == d for x, _, d in pairs]
        conditions = [a == b for series in (column, diagonal) for a, b in zip(series, series[1:])]
        if midpoints:
            for middle in triple:
                a, b = (p for p in triple if p != middle)
                x, y, diagonal = (self.midpoint_test(a, middle, b, axis) for axis in range(3))
                conditions.extend((x == y, x == diagonal))
        if self.polynomial_points is not None:
            determinant = self.linear_determinant(triple)
            if determinant is not None:
                conditions.append(determinant)
        return conditions
