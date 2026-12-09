"""Count the lines on the residual seven-diagonal rectangle curves."""

import argparse
from collections import Counter, defaultdict
from csv import DictReader
from functools import cache
from itertools import combinations
import json
from pathlib import Path

from flint import fmpq, fmpq_mpoly_ctx, fmpq_poly, fmpz_poly
import sympy as sp

from classical_extensions import cross, dot
from grid_direction_symmetry import read_matching
from grid_global import counts_at
from grid_orbit_rectangles import analyze
from grid_real import cells_for, project


SHIFTS = ((0, 0, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0),
          (1, 1, 1, 1), (0, 1, 1, 1), (0, 1, 0, 0))


def finite_count(points, denominator, cells, mates, zero):
    """Count the finite triples after checking distinct grid coordinates."""
    if zero(denominator):
        return None
    for i, j in combinations(range(14), 2):
        x, y = (a - b for a, b in zip(points[i], points[j]))
        if (cells[i][0] != cells[j][0] and zero(x)
                or cells[i][1] != cells[j][1] and zero(y)
                or mates[i] != j and zero(x - y)):
            return None
    triples = []
    for i, j, k in combinations(range(14), 3):
        ax, ay = (a - b for a, b in zip(points[j], points[i]))
        bx, by = (a - b for a, b in zip(points[k], points[i]))
        if zero(ax * by - ay * bx):
            triples.append((i, j, k))
    return counts_at(triples, 22)


def projective_recount(points, denominator, factor, in_y):
    """Independently count the distinct lines in an admissible algebraic fiber."""
    scale = in_y(denominator).rem(factor)
    zero = sp.Poly(0, factor.gen, domain=factor.domain)
    one = zero + 1
    coordinates = [(in_y(x).rem(factor), in_y(y).rem(factor), scale) for x, y in points]
    coordinates.extend(((one, zero, zero), (zero, one, zero), (one, one, zero)))
    incidence = defaultdict(set)
    for i, j in combinations(range(len(coordinates)), 2):
        line = [p.rem(factor) for p in cross(coordinates[i], coordinates[j])]
        inverse = next(p for p in line if not p.is_zero).invert(factor)
        key = tuple((p * inverse).rem(factor) for p in line)
        incidence[key].update((i, j))
    return sum(len(on_line) == 3 for on_line in incidence.values())


def line_upper(possible, forced):
    """Bound the number of AAB triples without reusing a point pair."""
    pair_owner = {}
    used = defaultdict(set)
    for point, a, b in forced:
        if (a, b) in pair_owner or a in used[point] or b in used[point]:
            return 0
        pair_owner[a, b] = point
        used[point].update((a, b))
    available = defaultdict(set)
    pairs = set(pair_owner)
    for point, a, b in possible:
        if (a, b) not in pair_owner and a not in used[point] and b not in used[point]:
            available[point].update((a, b))
            pairs.add((a, b))
    return min(len(pairs), len(forced) + sum(len(s) // 2 for s in available.values()))


def chart_pairs(eq):
    for point in (10, 12):
        for i, j in combinations(eq[point], 2):
            if len(set(i[1]) | set(j[1])) == 4:
                yield i[0], j[0]
    for i, j in combinations((9, 11, 13), 2):
        for left, a in eq[i]:
            for right, b in eq[j]:
                if a != b:
                    yield left, right


def factor_fibers(curve, x_factor, forms, denominator, coordinates, cells, mates, stats):
    """Test every algebraic fiber over a factor of the projected abscissa."""
    x, y = sp.symbols("x y")
    q = sp.Poly.from_list([sp.Integer(int(c)) for c in reversed(x_factor.coeffs())], x)
    if q.degree() == 1:
        generator = -q.TC() / q.LC()
        field = sp.QQ
    else:
        generator = sp.CRootOf(q.as_expr(), 0)
        field = sp.QQ.algebraic_field(generator)
    power = [field.one]
    a = field.from_sympy(generator)

    def in_y(p):
        coefficients = {}
        for (i, j), c in p.to_dict().items():
            while len(power) <= i:
                power.append(power[-1] * a)
            coefficient = field.from_sympy(sp.Rational(int(c.numerator), int(c.denominator)))
            coefficients[j] = coefficients.get(j, field.zero) + coefficient * power[i]
        return sp.Poly.from_dict({(j,): c for j, c in coefficients.items()}, y, domain=field)

    univariate = in_y(curve)
    if univariate.is_zero:
        raise ArithmeticError("A projected factor divides the content of the curve")
    maximum = 0
    for factor, _ in univariate.factor_list()[1]:
        stats["algebraic_fibers"] += 1

        def zero(p):
            return in_y(p).rem(factor).is_zero

        if zero(denominator):
            continue
        forced = [triple for triple, g in forms.items() if zero(g)]
        if line_upper(forced, forced) < 13:
            continue
        stats["fibers_with_13_aab"] += 1
        total = finite_count(coordinates, denominator, cells, mates, zero)
        if total is not None:
            if projective_recount(coordinates, denominator, factor, in_y) != total:
                raise ArithmeticError("The projective and determinant line counts differ")
            stats["admissible_fibers"] += 1
        maximum = max(maximum, total or 0)
    return maximum


def search_curve(cells, mates, points, variables, concurrence, equation):
    context = fmpq_mpoly_ctx.get(tuple(map(str, variables)), "lex")

    def poly(expr):
        return context.from_dict({monomial: fmpq(int(coefficient.p), int(coefficient.q))
                                  for monomial, coefficient in sp.Poly(expr, *variables).terms()})

    curve = poly(sp.sympify(equation))
    box = [(*map(poly, point), poly(1)) for point in points[:8]]
    edges = {(i, j): cross(box[i], box[j]) for i, j in combinations(range(8), 2)
             if mates[i] != j and all(a != b for a, b in zip(cells[i], cells[j]))}
    x, y, d = cross(*(edges[tuple(edge)] for edge in concurrence[:2]))
    if not d % curve:
        raise ArithmeticError("The anchor is identically at infinity")

    equations = defaultdict(list)
    for point, (xu, xv, yu, yv) in enumerate(SHIFTS, 8):
        for pair, (a, b, c) in edges.items():
            equations[point].append(((a*xu + b*yu, a*xv + b*yv, (a*x + b*y + c*d) % curve), pair))
    tris = {(p, i, j): line for p, lines in equations.items() for line, (i, j) in lines}

    @cache
    def projected_factors(coefficients):
        g = context.from_dict(dict(coefficients))
        resultant = curve.resultant(g, 1)
        if not resultant:
            raise ArithmeticError("Nonzero residue has identically zero resultant")
        if resultant.degrees()[1] > 0:
            raise ArithmeticError("Projection did not eliminate its ordinate")
        values = resultant.to_dict()
        q = fmpq_poly([values.get((i, 0), 0) for i in range(resultant.degrees()[0] + 1)])
        return tuple(tuple(f.coeffs()) for f, _ in q.numer().factor()[1])

    def factors(g):
        normal = g / g.leading_coefficient()
        return projected_factors(tuple(sorted(normal.to_dict().items())))

    seen = set()
    stats = Counter()
    maximum = 0
    for first, second in chart_pairs(equations):
        s, t, w = (p % curve for p in cross(first, second))
        if not w:
            continue
        key = tuple(str(p / w.leading_coefficient()) for p in (s, t, w))
        if key in seen:
            continue
        seen.add(key)
        stats["charts"] += 1
        forms = {triple: dot(line, (s, t, w)) % curve for triple, line in tris.items()}
        forced = [triple for triple, g in forms.items() if not g]
        if line_upper(forms, forced) < 13:
            stats["pair_conflicts_or_bound"] += 1
            continue
        by_factor = defaultdict(list)
        for triple, g in forms.items():
            if g and g.total_degree() > 0:
                for factor in factors(g):
                    by_factor[factor].append(triple)
        eligible = [key for key, extra in by_factor.items() if line_upper(extra, forced) >= 13]
        generic = len(forced) >= 13
        if not eligible and not generic:
            stats["projection_bound"] += 1
            continue

        denominator = d * w % curve
        positions = [(a*denominator % curve, b*denominator % curve) for a, b, _ in box]
        positions.extend(((x*w + xu*s + xv*t) % curve, (y*w + yu*s + yv*t) % curve)
                         for xu, xv, yu, yv in SHIFTS)
        if generic:
            stats["generic_exception"] += 1
            value = finite_count(positions, denominator, cells, mates, lambda p: not p % curve)
            if value is not None:
                # Extra triples away from the generic point can raise this count.
                # Until their zeros are audited, keep the whole chart open.
                stats["generic_unresolved"] += 1
                maximum = max(maximum, value)
        for key in eligible:
            stats["projected_factors"] += 1
            value = factor_fibers(curve, fmpz_poly(list(key)), forms, denominator, positions, cells, mates, stats)
            maximum = max(maximum, value)
    return dict(stats), maximum


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbits", type=Path)
    parser.add_argument("--orbit", type=int, choices=(29, 42), action="append")
    parser.add_argument("--reverse-projection", action="store_true", help="project onto the second rectangle parameter")
    args = parser.parse_args()
    with args.orbits.open() as stream:
        rows = list(DictReader(stream))
    for orbit in args.orbit or (29, 42):
        row = rows[orbit]
        cycles, mates = read_matching(row)
        cells = cells_for(cycles)
        points, _ = project(cells, 0, mates)
        data = analyze(orbit, row)
        variables = tuple(map(sp.Symbol, data["box_parameters"]))
        if args.reverse_projection:
            variables = variables[::-1]
        for record in data["representatives"]:
            for equation in record["concurrency_factors"]:
                stats, maximum = search_curve(cells, mates, points, variables, record["edges"], equation)
                print(json.dumps({"orbit": orbit, "concurrence": record["edges"], "curve": equation,
                                  "projection": str(variables[0]), "maximum_of_checked_fibers": maximum or None,
                                  "excludes_42": maximum < 42 and stats.get("generic_unresolved", 0) == 0,
                                  **stats}, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
