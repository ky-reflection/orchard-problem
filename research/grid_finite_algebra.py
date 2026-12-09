"""Find an exact univariate shape via multiplication in a finite quotient."""

from collections import deque

from flint import fmpq, fmpq_mat, fmpq_poly
import sympy as sp
from sympy.polys.rings import ring


def standard_monomials(basis, limit=48):
    leaders = [p.LM(order=basis.order).exponents for p in basis.polys]
    one = (0,) * len(basis.gens)
    pending = deque([one])
    seen = {one}
    monomials = []
    while pending:
        monomial = pending.popleft()
        monomials.append(monomial)
        if len(monomials) > limit:
            return None
        for axis in range(len(one)):
            multiple = tuple(d + (j == axis) for j, d in enumerate(monomial))
            if multiple in seen:
                continue
            seen.add(multiple)
            if not any(all(d >= m for d, m in zip(multiple, lead)) for lead in leaders):
                pending.append(multiple)
    return monomials


def multiplication_matrices(basis, monomials):
    algebra, *variables = ring(basis.gens, sp.QQ, basis.order)
    divisors = [algebra.from_dict(dict(p.terms())) for p in basis.polys]
    powers = [algebra.from_dict({monomial: 1}) for monomial in monomials]
    position = {key: i for i, key in enumerate(monomials)}
    m = len(monomials)
    for variable in variables:
        matrix = fmpq_mat(m, m)
        for column, power in enumerate(powers):
            for monomial, coefficient in (variable * power).rem(divisors).items():
                matrix[position[monomial], column] = fmpq(int(coefficient.numerator), int(coefficient.denominator))
        yield matrix


def trace_product(left, right):
    return sum(a * b for a, b in zip(left.entries(), right.transpose().entries()))


def projection_polynomials(matrices, coordinate):
    characteristic = coordinate.charpoly()
    projection = characteristic // characteristic.gcd(characteristic.derivative())
    degree = projection.degree()
    powers = [coordinate ** 0]
    for _ in range(degree - 1):
        powers.append(powers[-1] * coordinate)
    traces = [sum(power[i, i] for i in range(power.nrows())) for power in powers]
    for i in range(degree, 2 * degree - 1):
        traces.append(-sum(projection[j] * traces[i - degree + j] for j in range(degree)))
    moments = fmpq_mat([[traces[i + j] for j in range(degree)] for i in range(degree)])
    targets = fmpq_mat([[trace_product(matrix, power) for matrix in matrices] for power in powers])
    coefficients = moments.solve(targets)

    # Trace moments may average several points with the same projection.
    # Checking nilpotence proves the recovered coordinates on every point.
    nilpotent = fmpq_poly([0] * coordinate.nrows() + [1])
    for j, matrix in enumerate(matrices):
        residual = matrix - sum((coefficients[k, j] * power for k, power in enumerate(powers)),
                                fmpq_mat(matrix.nrows(), matrix.ncols()))
        if residual.charpoly() != nilpotent:
            return None
    return projection, coefficients


def univariate_shape(basis):
    """Return a square-free polynomial and coordinates, or decline this quotient."""
    monomials = standard_monomials(basis)
    if monomials is None or len(monomials) < 4:
        return None
    matrices = tuple(multiplication_matrices(basis, monomials))
    m = len(monomials)
    zero = fmpq_mat(m, m)
    for scale in (0, 2, 3):
        coordinate = matrices[-1] if scale == 0 else sum(
            (scale**i * matrix for i, matrix in enumerate(matrices)), zero)
        result = projection_polynomials(matrices, coordinate)
        if result is None:
            continue
        projection, coefficients = result
        t = sp.Dummy("t")

        def rational(value):
            return sp.Rational(int(value.numerator), int(value.denominator))

        polynomial = sp.Poly.from_list([rational(p) for p in reversed(projection.coeffs())], t, domain=sp.QQ)
        expressions = {v: sp.Add(*(rational(coefficients[k, j]) * t**k for k in range(projection.degree())))
                       for j, v in enumerate(basis.gens)}
        return polynomial, expressions
    return None
