"""Bound two-point extensions of the real B15 parameter family."""

from collections import Counter
from itertools import combinations
import json

import sympy as sp

from classical_extensions import cross, dot, lines, normalize


def meet(p, q):
    coordinates = tuple(sp.expand(v) for v in cross(p, q))
    common = sp.gcd_list(coordinates)
    return tuple(sp.cancel(v / common) for v in coordinates)


def dual_points(a, b):
    # Section 4 of Lampa-Baczyńska and Szpond. Construct the line coefficients
    # by joins and intersections, then regard them as dual points.
    p = {1: (1, 0, 0), 2: (0, 1, 0), 3: (0, 0, 1), 4: (1, 1, 1), 5: (a, a, 1)}
    l14 = meet(p[1], p[4])
    l24 = meet(p[2], p[4])
    l34 = meet(p[3], p[4])
    l15 = meet(p[1], p[5])
    l25 = meet(p[2], p[5])
    p[6], p[7] = meet(l14, l25), meet(l24, l15)
    l36, l37 = meet(p[3], p[6]), meet(p[3], p[7])
    p[8], p[9] = meet(l14, l37), meet(l24, l36)
    l28, l19 = meet(p[2], p[8]), meet(p[1], p[9])
    p[11], p[12] = meet(l37, l19), meet(l36, l28)
    p[13], p[14] = meet(l25, l37), meet(l15, l36)
    p[15] = (b, b, 1)
    l1415, l1315 = meet(p[14], p[15]), meet(p[13], p[15])
    p[16], p[17] = meet(l28, l1315), meet(l19, l1415)
    l1116, l1217 = meet(p[11], p[16]), meet(p[12], p[17])
    p[18], p[19] = meet(l14, l1116), meet(l24, l1217)
    p[20], p[21] = meet(l15, l28), meet(l25, l19)
    l1820, l1921 = meet(p[18], p[20]), meet(p[19], p[21])
    return [l14, l24, l34, l15, l25, l36, l37, l28, l19, l1415,
            l1315, l1116, l1217, l1820, l1921]


def specialization(points, a, b, value):
    field = sp.QQ.algebraic_field(sp.sqrt(5))
    b_value = sp.cancel(value / (1 + value**2))
    # Convert the scalar parameters once, so no numerical tolerances enter
    # either the specialization or the line count.
    substitute = {a: value, b: b_value}
    specialized = [
        normalize(tuple(field.from_sympy(sp.simplify(v.subs(substitute, simultaneous=True))) for v in point))
        for point in points
    ]
    determined = lines(specialized)
    assert len(set(specialized)) == 15
    assert Counter(map(len, determined.values())) == {2: 12, 3: 31}
    ordinary = [line for line, indices in determined.items() if len(indices) == 2]
    candidates = {normalize(cross(p, q)) for p, q in combinations(ordinary, 2)} - set(specialized)
    concurrency = Counter(sum(not dot(line, point) for line in ordinary) for point in candidates)
    assert concurrency == {2: 39, 6: 1}
    return {"a": str(value), "b": str(b_value), "concurrency": concurrency}


def main():
    a, b = sp.symbols("a b")
    equation = (1 - a - a**2) * b**2 + (a**4 + a**2) * b - a**3
    basis = sp.groebner([equation], b, a, domain=sp.QQ)
    points = dual_points(a, b)

    def reduce(expression):
        return basis.reduce(sp.expand(expression))[1]

    triples = [t for t in combinations(range(15), 3)
               if reduce(dot(cross(points[t[0]], points[t[1]]), points[t[2]])) == 0]
    used = {pair for t in triples for pair in combinations(t, 2)}
    ordinary = [pair for pair in combinations(range(15), 2) if pair not in used]
    assert len(triples) == 31 and len(used) == 93 and len(ordinary) == 12

    def projection(expression):
        polynomial = reduce(expression)
        return sp.Poly(sp.resultant(equation, polynomial, b), a, domain=sp.QQ).sqf_part()

    ordinary_lines = {edge: meet(points[edge[0]], points[edge[1]]) for edge in ordinary}
    factors = Counter()
    enumerated = 0
    for matching in combinations(ordinary, 5):
        if len({v for edge in matching for v in edge}) != 10:
            continue
        enumerated += 1
        first, second, *other = (ordinary_lines[edge] for edge in matching)
        intersection = meet(first, second)
        polynomials = [projection(dot(intersection, line)) for line in other]
        quotient = sp.gcd(sp.gcd(polynomials[0], polynomials[1]), polynomials[2])
        assert not quotient.is_zero
        factors.update(factor.monic().as_expr() for factor, _ in quotient.factor_list()[1])

    assert enumerated == 48
    exceptional = a**2 + a - 1
    assert {p for p in factors if sp.Poly(p, a).count_roots()} == {a, a - 1, a + 1, exceptional}
    assert equation.subs(a, -1).expand() == ((b + 1)**2).expand()
    specializations = [
        specialization(points, a, b, (-1 + sign * sp.sqrt(5)) / 2) for sign in (1, -1)
    ]
    print(json.dumps({
        "base_three_point_lines": len(triples),
        "ordinary_edges": ordinary,
        "five_edge_matchings": enumerated,
        "projection_factors": [
            {"factor": str(factor), "cases": cases, "real_roots": int(sp.Poly(factor, a).count_roots())}
            for factor, cases in sorted(factors.items(), key=lambda item: str(item[0]))
        ],
        "allowed_exceptional_specializations": specializations,
        "upper_bound_after_two_additions": 40,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
