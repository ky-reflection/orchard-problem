"""Count all finite triples on exact real solutions of fixed pivot matchings."""

import argparse
from collections import defaultdict
from functools import cache
from itertools import chain, combinations, permutations
import json
from pathlib import Path
import signal

import sympy as sp
from sympy.polys.orderings import ProductOrder, grevlex, lex
from sympy.polys.polyclasses import ANP

from grid_algebra import normalized
from grid_real import cells_for, pairings, project

try:
    from grid_finite_algebra import univariate_shape
except ModuleNotFoundError as error:
    if error.name != "flint":
        raise
    univariate_shape = None

try:
    from grid_groebner import native_groebner
except ImportError:
    native_groebner = None


def dimension(basis):
    if list(basis) == [1]:
        return -1
    supports = [
        {i for i, degree in enumerate(p.LM(order=basis.order).exponents) if degree}
        for p in basis.polys
    ]
    for size in range(len(basis.gens) + 1):
        for indices in combinations(range(len(basis.gens)), size):
            chosen = set(indices)
            if all(chosen & support for support in supports):
                return len(basis.gens) - size
    raise ValueError("Could not determine the dimension of a nonunit ideal")


def groebner(equations, variables, order="grevlex"):
    if native_groebner is not None:
        basis = native_groebner(equations, variables, order)
        if basis is not None:
            return basis
    return sp.groebner(equations, *variables, domain=sp.QQ, order=order)


def strip_nonzero_factors(basis, forbidden):
    while not basis.is_zero_dimensional and list(basis) != [1]:
        reduced = {normalized(basis.reduce(f)[1], basis.gens) for f in forbidden}
        if 0 in reduced:
            return groebner([1], basis.gens)
        nonzero = reduced | forbidden
        new_equations = []
        for equation in basis:
            factors = sp.factor_list(equation, *basis.gens)[1]
            keep = [(f, e) for f, e in factors if normalized(f, basis.gens) not in nonzero]
            if len(keep) < len(factors):
                new_equations.append(sp.prod(f**e for f, e in keep))
        if not new_equations:
            break
        next_basis = groebner([*basis, *new_equations], basis.gens)
        if next_basis == basis:
            break
        basis = next_basis
    return basis


def saturate(basis, forbidden):
    basis = strip_nonzero_factors(basis, forbidden)
    used = []
    for f in sorted(forbidden, key=lambda expression: (sp.count_ops(expression), str(expression))):
        current_dimension = dimension(basis)
        if current_dimension <= 0:
            break
        remainder = basis.reduce(f)[1]
        if remainder == 0:
            return groebner([1], basis.gens), used
        if remainder.is_constant():
            continue
        if sp.total_degree(f) != 1:
            continue
        # Invert f only when f=0 contains a maximal-dimensional component.
        # All allowed points satisfy f != 0 independently of this heuristic.
        v = next(variable for variable in basis.gens if variable in f.free_symbols)
        value = sp.solve(f, v)[0]
        restricted = groebner(
            [p.subs(v, value) for p in basis],
            [w for w in basis.gens if w != v],
        )
        if dimension(restricted) == current_dimension:
            inverse = sp.Dummy("inverse")
            order = ProductOrder((lex, lambda v: v[:1]), (grevlex, lambda v: v[1:]))
            extended = groebner([*basis, inverse * f - 1], (inverse, *basis.gens), order)
            basis = groebner([p for p in extended if inverse not in p.free_symbols], basis.gens)
            used.append(str(f))
    return basis, used


def determinants(points):
    triples = {}
    for triple in combinations(range(len(points)), 3):
        (ax, ay), (bx, by), (cx, cy) = (points[i] for i in triple)
        triples[triple] = sp.expand((bx - ax) * (cy - ay) - (cx - ax) * (by - ay))
    return triples


def counts_at(triples, fixed):
    used = set()
    for triple in triples:
        for pair in combinations(triple, 2):
            if pair in used:
                # Four or more collinear finite points are ruled out at the target.
                return None
            used.add(pair)
    return fixed + len(triples)


def verify_lines(points, coordinates, factor, expected):
    # Independently identify all projective lines by normalized homogeneous
    # coefficients in Q[t]/(factor), including the three points at infinity.
    modulus = factor.rep.to_list()

    def in_field(expression):
        coefficients = sp.Poly(expression, factor.gen, domain=sp.QQ).rem(factor).rep.to_list()
        return ANP(coefficients, modulus, sp.QQ)

    one, zero = in_field(1), in_field(0)
    finite = [
        (in_field(x.xreplace(coordinates)), in_field(y.xreplace(coordinates)), one)
        for x, y in points
    ]
    projective = finite + [
        (one, zero, zero),
        (zero, one, zero),
        (one, one, zero),
    ]
    lines = defaultdict(set)
    for (i, (a, b, c)), (j, (d, e, f)) in combinations(enumerate(projective), 2):
        coefficients = (b * f - c * e, c * d - a * f, a * e - b * d)
        first = next(value for value in coefficients if value)
        key = tuple(tuple((value / first).to_list()) for value in coefficients)
        lines[key].update((i, j))
    count = None if any(len(line) > 3 for line in lines.values()) else sum(
        len(line) == 3 for line in lines.values()
    )
    if count != expected:
        raise ValueError(f"Line count for {factor.as_expr()} disagrees with determinant count")


def evaluate_univariate(factor, variables, coordinates, polynomials):
    # Evaluate at the entire irreducible factor at once. Powers of the
    # coordinate residues are reused across all 364 determinants.
    modulus = factor.rep.to_list()
    one = ANP([sp.QQ.one], modulus, sp.QQ)
    zero = ANP([], modulus, sp.QQ)
    residues = [
        ANP(sp.Poly(coordinates[v], factor.gen, domain=sp.QQ).rem(factor).rep.to_list(), modulus, sp.QQ)
        for v in variables
    ]

    @cache
    def power(index, exponent):
        return one if exponent == 0 else residues[index]**exponent

    @cache
    def monomial(exponents):
        value = one
        for index, exponent in enumerate(exponents):
            if exponent:
                value *= power(index, exponent)
        return value

    def value(polynomial):
        result = zero
        for exponents, coefficient in polynomial.rep.to_dict().items():
            result += monomial(exponents) * coefficient
        return result

    return [value(polynomial) for polynomial in polynomials]

def covering_equations(basis, forbidden, triples, target):
    forced = set()
    forced_count = 0
    nonzero = {normalized(basis.reduce(f)[1], basis.gens) for f in forbidden}
    if 0 in nonzero:
        return []
    groups = defaultdict(list)
    for triple, equation in triples.items():
        residue = normalized(basis.reduce(equation)[1], basis.gens)
        pairs = set(combinations(triple, 2))
        if residue == 0:
            if forced & pairs:
                return []
            forced.update(pairs)
            forced_count += 1
        elif residue != 1 and residue not in nonzero:
            groups[residue].extend(pairs)
    if forced_count >= target:
        return None

    # Equal normalized remainders vanish together. Reject any group that
    # would reuse a pair internally or on an already forced line.
    by_pair = defaultdict(int)
    equations = []
    for equation, pairs in groups.items():
        if len(set(pairs)) < len(pairs) or forced.intersection(pairs):
            continue
        bit = 1 << len(equations)
        equations.append(equation)
        for pair in pairs:
            by_pair[pair] |= bit

    # Delete a set of groups until too few point pairs are left. Any
    # realization meeting the target must satisfy at least one deleted group.
    needed = 3 * (target - forced_count)
    deleted = 0
    masks = list(by_pair.values())
    while len(masks) >= needed:
        deleted |= min(masks, key=int.bit_count)
        masks = [mask & ~deleted for mask in masks if mask & ~deleted]
    return [eq for i, eq in enumerate(equations) if deleted & (1 << i)]


def certify_threshold(basis, forbidden, triples, fixed, threshold, stats):
    if list(basis) == [1] or any(basis.reduce(f)[1] == 0 for f in forbidden):
        return True
    if basis.is_zero_dimensional:
        records, complete = finite_components(basis, forbidden, triples, list(basis), fixed)
        return complete and all(
            c["three_point_lines"] is None or c["three_point_lines"] < threshold for c in records
        )
    covering = covering_equations(basis, forbidden, triples, threshold - fixed)
    if covering is None:
        return False
    stats["pair_cuts"] += 1
    for equation in covering:
        stats["slices"] += 1
        section, _ = saturate(groebner([*basis, equation], basis.gens), forbidden)
        if not certify_threshold(section, forbidden, triples, fixed, threshold, stats):
            return False
    return True


def shape_components(basis, projection, shape, forbidden, triples, original, fixed, check_points):
    explicit = [sp.Poly(p, *basis.gens, domain=sp.QQ) for p in (*forbidden, *original, *triples.values())]
    records = []
    for factor, _ in projection.factor_list()[1]:
        real_roots = int(factor.count_roots())
        if real_roots == 0:
            continue
        finite = evaluate_univariate(factor, basis.gens, shape, explicit)
        if not all(finite[:len(forbidden)]):
            continue
        if any(finite[len(forbidden):len(forbidden) + len(original)]):
            raise ValueError("A univariate component violates the original equations")
        zeros = [triple for triple, residue in zip(triples, finite[len(forbidden) + len(original):])
                 if not residue]
        count = counts_at(zeros, fixed)
        if check_points is not None:
            verify_lines(check_points, shape, factor, count)
        records.append({"parameter": str(projection.gen), "polynomial": str(factor.as_expr()),
                        "real_roots": real_roots, "three_point_lines": count})
    return records


def finite_components(basis, forbidden, triples, original, fixed, check_points=None):
    fast = None if univariate_shape is None else univariate_shape(basis)
    if fast is not None:
        projection, shape = fast
        return shape_components(basis, projection, shape, forbidden, triples, original, fixed, check_points), True
    # Try a different last variable if the first projection does not separate
    # all the allowed solutions. Never count an unresolved component as empty.
    unresolved = None
    for parameter in reversed(basis.gens):
        order = tuple(v for v in basis.gens if v != parameter) + (parameter,)
        graded = basis if order == basis.gens else groebner(basis, order)
        lex_basis = graded.fglm("lex")
        univariate = next(sp.Poly(p, parameter) for p in lex_basis if p.free_symbols == {parameter})
        records = []
        all_resolved = True
        shape = {v: lex_basis.reduce(v)[1] for v in basis.gens}
        separates = all(not (expr.free_symbols - {parameter}) for expr in shape.values())
        if separates:
            return shape_components(basis, univariate, shape, forbidden, triples, original, fixed, check_points), True
        obstructions = [
            sp.Poly(reduced, parameter, domain=sp.QQ)
            for f in forbidden
            if not ((reduced := lex_basis.reduce(f)[1]).free_symbols - {parameter})
        ]
        for factor, _ in univariate.factor_list()[1]:
            real_roots = int(factor.count_roots())
            if real_roots == 0 or any(f.rem(factor).is_zero for f in obstructions):
                continue
            if factor.degree() == 1:
                root = -factor.TC() / factor.LC()

                def specialized(expr):
                    return expr.subs(parameter, root)

                remaining = order[:-1]
                equations = [specialized(g) for g in lex_basis]
                conditions = [specialized(f) for f in forbidden]
                if any(f == 0 for f in conditions):
                    continue
                fiber = groebner(equations, remaining)
                if list(fiber) == [1] or any(fiber.reduce(f)[1] == 0 for f in conditions):
                    continue
                if not fiber.is_zero_dimensional:
                    raise ValueError("An exact singleton fiber of a finite system is not finite")
                finite_triples = {t: specialized(d) for t, d in triples.items()}
                points = None if check_points is None else [tuple(map(specialized, p)) for p in check_points]
                fibers, solved = finite_components(
                    fiber, conditions, finite_triples, list(map(specialized, original)), fixed, points,
                )
                for result in fibers:
                    result["fixed_coordinate"] = [str(parameter), str(root)]
                records.extend(fibers)
                all_resolved &= solved
                continue
            component = groebner([*graded, factor.as_expr()], order)
            if list(component) == [1]:
                continue
            if any(component.reduce(f)[1] == 0 for f in forbidden):
                continue
            component = component.fglm("lex")
            coordinates = {v: component.reduce(v)[1] for v in basis.gens}
            if any(expr.free_symbols - {parameter} for expr in coordinates.values()):
                all_resolved = False
                continue
            if any(component.reduce(eq)[1] != 0 for eq in original):
                raise ValueError("A purported component violates the original equations")
            zeros = [triple for triple, q in triples.items() if component.reduce(q)[1] == 0]
            count = counts_at(zeros, fixed)
            if check_points is not None:
                verify_lines(check_points, coordinates, factor, count)
            records.append({
                "parameter": str(parameter),
                "polynomial": str(factor.as_expr()),
                "real_roots": real_roots,
                "three_point_lines": count,
            })
        if all_resolved:
            return records, True
        if unresolved is None or len(records) > len(unresolved):
            unresolved = records
    return unresolved, False


def rational_chart(case, branch, variables, matching):
    t = sp.Symbol("t")
    if case == 1 and tuple(map(tuple, matching)) == ((2, 8), (3, 6), (4, 10), (5, 11), (9, 12)):
        y1, y2, y3, y5, y6 = variables
        z = (t - 1) / (2 * t**2 - 2 * t + 1)
        u = t * z
        v = z * (2 * t**2 - t + 1) / t**2
        return t, y3 / y6, {
            y1: -4 * u * z + 2 * u - 2 * v * z - 3 * v + 4 * z**2 + 4 * z + 1,
            y2: -2 * u * z + 2 * u - v * z - v + 2 * z**2 + 2 * z,
            y3: u,
            y5: v,
            y6: z,
        }
    if (case, branch) == (1, 0):
        y1, y2, y3, y5, y6 = variables
        y2_value = t**2 / (1 - t**2)
        return t, y5, {y1: 2 * y2_value - t**2, y2: y2_value,
                       y3: t**4 + t**2, y5: t, y6: t**2}
    if (case, branch) == (9, 1):
        x1, y0, y2, y4, y5 = variables
        y4_value = t**2 / (t + 1)
        return t, y5, {x1: (2 * y4_value**2 + 6 * y4_value - 2 * t**2 - 2 * t) / (t + 2),
                       y0: 2 * y4_value**2 + 7 * y4_value - 2 * t**2 - 2 * t,
                       y2: 2 * y4_value**2 + 4 * y4_value - 2 * t**2, y4: y4_value, y5: t}
    if (case, branch) == (10, 8):
        y1, y2, y3, y4, y5 = variables
        chart = {y3: t**3 / (1 - t**2), y4: t**2 / (1 - t**2), y5: t**4 / (1 - t**2)}
        chart[y1] = -chart[y4] * chart[y5]
        chart[y2] = chart[y1] - chart[y5]
        return t, y3 / y4, chart
    return None


class UncertifiedChart(ValueError):
    pass


def assert_nonzero(basis, expression, forbidden):
    polynomial = sp.cancel(expression).as_numer_denom()[0]
    if polynomial == 0:
        raise UncertifiedChart("A chart denominator is identically zero")
    for factor, _ in sp.factor_list(polynomial, *basis.gens)[1]:
        restricted = groebner([*basis, factor], basis.gens)
        if list(restricted) != [1] and all(
            restricted.reduce(sp.expand(f**exponent))[1] != 0
            for exponent in (1, 2) for f in forbidden
        ):
            raise UncertifiedChart(f"Unverified excluded denominator: {factor}")


def chart_components(basis, chart, forbidden, points, original, fixed):
    t, inverse, coordinates = chart
    coordinates = {variable: sp.cancel(function) for variable, function in coordinates.items()}
    # Check both coverage of every allowed solution and the converse.
    assert_nonzero(basis, inverse.as_numer_denom()[1], forbidden)
    excluded = []
    for variable, function in coordinates.items():
        denominator = function.as_numer_denom()[1]
        assert_nonzero(basis, denominator.subs(t, inverse), forbidden)
        identity = sp.cancel(variable - function.subs(t, inverse)).as_numer_denom()[0]
        if basis.reduce(identity)[1] != 0:
            raise UncertifiedChart(f"Unverified parametrization identity: {identity}")
        excluded.append(denominator)
    if any(sp.cancel(eq.subs(coordinates)) != 0 for eq in original):
        raise UncertifiedChart("Chart does not satisfy an original equation identically")
    scale = sp.lcm(excluded, t)
    excluded.extend(sp.cancel(scale * f.xreplace(coordinates)) for f in forbidden)
    if 0 in excluded:
        return []

    @cache
    def factors(poly):
        return {factor.monic() for factor, _ in poly.factor_list()[1]}

    def poly(expression):
        return sp.Poly(expression, t, domain=sp.QQ)

    forbidden_factors = set().union(*(factors(poly(f).monic()) for f in excluded))
    finite = [(poly(sp.cancel(scale * x.xreplace(coordinates))),
               poly(sp.cancel(scale * y.xreplace(coordinates)))) for x, y in points]
    forced = []
    exceptional = {}
    for triple in combinations(range(len(finite)), 3):
        (ax, ay), (bx, by), (cx, cy) = (finite[i] for i in triple)
        numerator = (bx - ax) * (cy - ay) - (cx - ax) * (by - ay)
        if numerator.is_zero:
            forced.append(triple)
        else:
            for factor in factors(numerator.monic()) - forbidden_factors:
                exceptional.setdefault(factor, []).append(triple)
    records = [{"parameter": str(t), "polynomial": None,
                "three_point_lines": counts_at(forced, fixed)}]
    for factor, extra in sorted(exceptional.items(), key=lambda item: str(item[0])):
        real_roots = int(factor.count_roots())
        if real_roots:
            records.append({
                "parameter": str(t),
                "polynomial": str(factor.as_expr()),
                "real_roots": real_roots,
                "three_point_lines": counts_at(forced + extra, fixed),
            })
    return records


def triangular_charts(basis):
    """Try to solve the basis successively by linear equations over a parameter."""
    t = sp.Dummy("t")
    for parameter in reversed(basis.gens):
        coordinates = {parameter: t}
        equations = [p.xreplace(coordinates) for p in basis]
        while len(coordinates) < len(basis.gens):
            for i, equation in enumerate(equations):
                unknown = equation.free_symbols - {t}
                if len(unknown) != 1:
                    continue
                v = unknown.pop()
                polynomial = sp.Poly(sp.cancel(equation).as_numer_denom()[0], v)
                if polynomial.degree() != 1:
                    continue
                value = sp.cancel(-polynomial.TC() / polynomial.LC())
                coordinates[v] = value
                equations.pop(i)
                equations = [p.xreplace({v: value}) for p in equations]
                break
            else:
                break
        if len(coordinates) == len(basis.gens):
            yield t, parameter, coordinates


def quadratic_curve_charts(basis):
    """Parametrize a quadratic plane equation with linear square-free discriminant."""
    elimination = groebner(basis, basis.gens, "lex")
    reduced = {v: elimination.reduce(v)[1] for v in basis.gens}
    plane = tuple(v for v in basis.gens if reduced[v] == v)
    if len(plane) != 2 or any(p.free_symbols - set(plane) for p in reduced.values()):
        return
    t = sp.Dummy("t")
    for z, w in permutations(plane):
        for equation in elimination:
            if equation.free_symbols - set(plane):
                continue
            polynomial = sp.Poly(equation, z)
            if polynomial.degree() != 2:
                continue
            a, b, c = (polynomial.nth(index) for index in (2, 1, 0))
            coefficient, factors = sp.factor_list(b*b - 4*a*c, w)
            square = sp.prod(f**(power // 2) for f, power in factors)
            square_free = sp.Poly(coefficient * sp.prod(f for f, power in factors if power % 2), w)
            if square_free.degree() != 1:
                continue
            w_value = (t*t - square_free.TC()) / square_free.LC()
            z_value = ((square*t - b) / (2*a)).subs(w, w_value)
            coordinates = {v: q.xreplace({w: w_value, z: z_value}) for v, q in reduced.items()}
            yield t, sp.cancel((2*a*z + b) / square), coordinates


def reduced_plane(basis, forbidden, triples):
    """Eliminate three coordinates using individually certified linear equations."""
    elimination = groebner(basis, basis.gens, "lex")
    reduced = {v: elimination.reduce(v)[1] for v in basis.gens}
    names = set(basis.gens)
    retained = {v for v in basis.gens if reduced[v] == v}
    candidates = {frozenset(p.free_symbols) for p in elimination if len(p.free_symbols) == 2}
    if len(retained) == 2:
        candidates.add(frozenset(retained))
    for pair in sorted(candidates, key=lambda q: (q != retained, tuple(sorted(map(str, q))))):
        coordinates = {v: expr for v, expr in reduced.items() if expr.free_symbols <= pair and v not in pair}
        denominators = set()
        while missing := names - pair - coordinates.keys():
            for equation in elimination:
                substituted = sp.cancel(equation.xreplace(coordinates)).as_numer_denom()[0]
                unknown = substituted.free_symbols & missing
                if len(unknown) != 1:
                    continue
                v = next(iter(unknown))
                linear = sp.Poly(substituted, v)
                if linear.degree() != 1:
                    continue
                coefficient = linear.LC()
                try:
                    assert_nonzero(basis, coefficient, forbidden)
                except UncertifiedChart:
                    continue
                coordinates[v] = sp.cancel(-linear.TC() / coefficient)
                denominators.add(coefficient)
                break
            else:
                break
        if missing:
            continue
        variables = tuple(v for v in basis.gens if v in pair)

        def numerator(poly):
            return sp.cancel(poly.xreplace(coordinates)).as_numer_denom()[0]

        plane = groebner([numerator(p) for p in elimination], variables)
        if dimension(plane) > 1:
            continue
        conditions = {normalized(numerator(p), variables) for p in forbidden | denominators}
        return plane, conditions - {sp.S.One}, {t: numerator(g) for t, g in triples.items()}
    return None


def certify_plane(plane, forbidden, triples, fixed, threshold, stats):
    if dimension(plane) < 1:
        return certify_threshold(plane, forbidden, triples, fixed, threshold, stats)
    common = sp.gcd_list(list(plane), *plane.gens)
    factors = sp.factor_list(common, *plane.gens)[1]
    pieces = [groebner([f], plane.gens) for f, _ in factors]
    residual = [sp.div(p, common, *plane.gens) for p in plane]
    if any(remainder != 0 for _, remainder in residual):
        raise ArithmeticError("The plane component gcd does not divide its equations")
    pieces.append(groebner([quotient for quotient, _ in residual], plane.gens))
    stats["plane_pieces"] = len(pieces)
    return all(certify_threshold(piece, forbidden, triples, fixed, threshold, stats) for piece in pieces)


def free_fiber_bound(basis, forbidden, triples, fixed):
    """Bound a literal free coordinate over a finite algebraic base."""
    variables = basis.gens
    occurring = set().union(*(p.free_symbols for p in basis))
    free = set(variables) - occurring
    if len(free) != 1:
        return None
    parameter = free.pop()
    coefficients = tuple(v for v in variables if v != parameter)
    for generator in reversed(coefficients):
        ordered = tuple(v for v in coefficients if v != generator) + (generator,)
        finite_base = groebner(basis, ordered)
        if not finite_base.is_zero_dimensional:
            continue
        lex_base = finite_base.fglm("lex")
        coordinates = {v: lex_base.reduce(v)[1] for v in coefficients}
        if any(remainder.free_symbols - {generator} for remainder in coordinates.values()):
            continue
        polynomial = next(sp.Poly(p, generator) for p in lex_base if p.free_symbols == {generator})
        upper = 0
        for factor, _ in polynomial.factor_list()[1]:
            if factor.count_roots() == 0:
                continue
            if factor.degree() == 1:
                value = -factor.TC() / factor.LC()
                field = sp.QQ
            else:
                value = sp.CRootOf(factor.as_expr(), 0)
                field = sp.QQ.algebraic_field(value)
            specialization = {v: q.subs(generator, value) for v, q in coordinates.items()}

            def specialize(expression):
                return sp.Poly(expression.xreplace(specialization), parameter, domain=field)

            conditions = list(map(specialize, forbidden))
            if any(q.is_zero for q in conditions):
                continue

            @cache
            def factors(q):
                return {part.monic() for part, _ in q.factor_list()[1]}

            prohibited = set().union(*(factors(q.monic()) for q in conditions))
            forced = []
            additional = defaultdict(list)
            for triple, q in triples.items():
                polynomial = specialize(q)
                if polynomial.is_zero:
                    forced.append(triple)
                else:
                    for part in factors(polynomial.monic()) - prohibited:
                        additional[part].append(triple)
            for extra in ([], *additional.values()):
                lines = counts_at(forced + extra, fixed)
                if lines is not None:
                    upper = max(upper, lines)
        return upper
    return None


def plane_reduction(basis, points, forbidden):
    # In this branch x6 is polynomial in y5,y6, and the two other
    # coordinates are linear equations after this substitution.
    x6, y1, y3, y5, y6 = basis.gens
    variables = (y5, y6)
    elimination = groebner(basis, basis.gens, "lex")
    x6_value = -next(p for p in elimination if p.free_symbols - {y5, y6} == {x6}).subs(x6, 0)
    coordinates = {
        x6: x6_value,
        y3: x6_value - y5**2 + y5*y6 + 1,
        y1: y5 + 1 - x6_value*y5/y6,
    }
    for variable, expr in coordinates.items():
        cancelled = sp.cancel(expr)
        assert_nonzero(basis, cancelled.as_numer_denom()[1], forbidden)
        relation = sp.cancel(variable - cancelled).as_numer_denom()[0]
        if basis.reduce(relation)[1] != 0:
            raise ValueError(f"Unverified plane projection: {relation}")

    def substituted(expr):
        return sp.cancel(expr.xreplace(coordinates)).as_numer_denom()[0]

    plane_forbidden = {normalized(substituted(f), variables) for f in forbidden}
    plane_forbidden |= {y6}
    plane_forbidden.discard(sp.S.One)
    plane = groebner([substituted(eq) for eq in elimination], variables)
    scaled_points = [tuple(sp.cancel(y6 * v.xreplace(coordinates)) for v in point) for point in points]
    return plane, plane_forbidden, determinants(scaled_points)


def pivot_matchings(cells, pivot, mates):
    ox, oy = cells[pivot]
    nodes = [i for i, (x, y) in enumerate(cells) if i != mates[pivot] and x != ox and y != oy]
    edges = {
        (a, b) for a, b in combinations(nodes, 2)
        if mates[a] != b and all(u != v for u, v in zip(cells[a], cells[b]))
    }
    return pairings(nodes, edges)


def prepare_projection(projected):
    points, original_forbidden = projected
    variables = tuple(sorted(set.union(*(v.free_symbols for p in points for v in p)), key=str))
    forbidden = {normalized(f, variables) for f in original_forbidden} - {sp.S.One}
    return variables, forbidden


def examine(record, case, branch, matching, projected, triples, chart_branch, threshold, check_lines,
            prepared=None, implied=()):
    points, _ = projected
    variables, forbidden = prepare_projection(projected) if prepared is None else prepared
    pivot = record["pivot"]
    original = [triples[tuple(sorted((pivot, a, b)))] for a, b in matching]
    fixed = 15 + (14 - record["singles"]) // 2
    # The auxiliary incidence search can derive finite triples. Its triples
    # with an infinity vertex are either baseline triples or unrelated to
    # this finite determinant system.
    original.extend(triples[t] for t in implied if t in triples)
    basis = groebner(original, variables)
    basis, inverted = saturate(basis, forbidden)
    chart = rational_chart(case, chart_branch, variables, matching)
    if list(basis) == [1] or any(basis.reduce(f)[1] == 0 for f in forbidden):
        components, complete = [], True
    elif basis.is_zero_dimensional:
        components, complete = finite_components(
            basis, forbidden, triples, original, fixed, points if check_lines else None,
        )
    elif chart is not None:
        components = chart_components(basis, chart, forbidden, points, original, fixed)
        complete = True
    else:
        components, complete = [], False
        if threshold is not None and dimension(basis) == 1:
            for chart in chain(triangular_charts(basis), quadratic_curve_charts(basis)):
                try:
                    components = chart_components(basis, chart, forbidden, points, original, fixed)
                except UncertifiedChart:
                    continue
                complete = True
                break
    maximum = max((c["three_point_lines"] for c in components if c["three_point_lines"] is not None), default=None)
    result = {
        "case": case,
        "branch": branch,
        "matching": matching,
        "dimension": dimension(basis),
        "inverted": inverted,
        "complete": complete,
        "max_three_point_lines": maximum,
        "components": components,
    }
    if threshold is not None and not complete:
        free_fiber = free_fiber_bound(basis, forbidden, triples, fixed)
        if free_fiber is not None and free_fiber < threshold:
            result["strict_upper_threshold"] = free_fiber + 1
            result["free_fiber_bound"] = free_fiber
            return result
        stats = {"pair_cuts": 0, "slices": 0}
        if case == 7 and tuple(map(tuple, matching)) == ((2, 4), (6, 11), (7, 10), (8, 13), (9, 12)):
            bound_basis, bound_forbidden, bound_triples = plane_reduction(basis, points, forbidden)
            stats["plane_projection"] = True
        else:
            bound_basis, bound_forbidden, bound_triples = basis, forbidden, triples
            plane = reduced_plane(basis, forbidden, triples) if result["dimension"] == 1 else None
            if plane is not None:
                bound_basis, bound_forbidden, bound_triples = plane
                stats["plane_projection"] = True
        certify = certify_plane if stats.get("plane_projection") else certify_threshold
        if certify(bound_basis, bound_forbidden, bound_triples, fixed, threshold, stats):
            result["strict_upper_threshold"] = threshold
        result["threshold_checks"] = stats
    return result


class Deadline(Exception):
    pass


def interrupt(_signum, _frame):
    raise Deadline


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", type=Path, help="grid_real.py split result")
    parser.add_argument("--case", type=int, action="append")
    parser.add_argument("--all-matchings", action="store_true")
    parser.add_argument("--threshold", type=int, help="exclude this many lines on unresolved charts")
    parser.add_argument("--resume", type=Path, help="rerun only unfinished branches from this output")
    parser.add_argument("--check-lines", action="store_true", help="recount lines on each finite field component")
    parser.add_argument("--timeout", type=float, default=10, help="seconds per matching")
    args = parser.parse_args()
    signal.signal(signal.SIGALRM, interrupt)
    resume = None
    if args.resume is not None:
        resume = {
            (entry["case"], entry["branch"])
            for line in args.resume.read_text().splitlines()
            if not (entry := json.loads(line))["complete"]
        }
    for case, line in enumerate(args.cases.read_text().splitlines()):
        if args.case is not None and case not in args.case:
            continue
        record = json.loads(line)
        cells = cells_for(record["cycles"])
        matchings = (
            pivot_matchings(cells, record["pivot"], record["mates"])
            if args.all_matchings else record["sat_matchings"]
        )
        projected = project(cells, record["pivot"], record["mates"])
        prepared = prepare_projection(projected)
        triples = determinants(projected[0])
        chart_branches = {
            tuple(map(tuple, matching)): i for i, matching in enumerate(record["sat_matchings"])
        }
        for branch, matching in enumerate(matchings):
            if resume is not None and (case, branch) not in resume:
                continue
            try:
                signal.setitimer(signal.ITIMER_REAL, args.timeout)
                chart_branch = chart_branches.get(tuple(map(tuple, matching)))
                result = examine(
                    record, case, branch, matching, projected, triples,
                    chart_branch, args.threshold, args.check_lines, prepared,
                )
            except Deadline:
                result = {"case": case, "branch": branch, "matching": matching, "complete": False, "timeout": True}
            finally:
                signal.setitimer(signal.ITIMER_REAL, 0)
            print(json.dumps(result, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
