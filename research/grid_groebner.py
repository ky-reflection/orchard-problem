"""Bounded exact Gröbner basis computation with FLINT."""

from flint import fmpz_mpoly_ctx, fmpz_mpoly_vec
import sympy as sp
from sympy.polys.polytools import GroebnerBasis, parallel_poly_from_expr


def native_groebner(equations, variables, order):
    orders = {"grevlex": "degrevlex", "lex": "lex"}
    if not isinstance(order, str) or order not in orders or not variables:
        return None
    polynomials, options = parallel_poly_from_expr(equations, *variables, domain=sp.QQ, order=order)
    context = fmpz_mpoly_ctx.get(tuple(f"v{i}" for i in range(len(variables))), orders[order])
    initial = []
    for polynomial in polynomials:
        if polynomial.is_zero:
            continue
        _, scaled = polynomial.clear_denoms(convert=True)
        initial.append(context.from_dict({m: int(c) for m, c in scaled.rep.to_dict().items()}))
    if not initial:
        return GroebnerBasis._new([], options)
    vectors = fmpz_mpoly_vec(initial, context)
    basis, success = vectors.buchberger_naive(limits=(72, 320, 3072))
    if not success:
        return None
    reduced = []
    for polynomial in basis.autoreduction(groebner=True):
        if polynomial:
            p = sp.Poly.from_dict({m: int(c) for m, c in polynomial.to_dict().items()}, *variables, domain=sp.QQ)
            reduced.append(p.mul_ground(1 / p.LC(order=options.order)))
    reduced.sort(key=lambda p: options.order(p.LM(order=options.order).exponents), reverse=True)
    return GroebnerBasis._new(reduced, options)
