"""Classify six ordinary tangents through one point for cyclic 15-point seeds."""

from itertools import combinations
import json

from sympy import CRootOf, Matrix, Poly, QQ, expand, factor_list, groebner, symbols

from classical_extensions import cross, data_for, dot, normalize, one_extension


def tangent_sources(target):
    ordinary = {i: (target - 2*i) % 15 for i in range(15) if (target - 3*i) % 15}
    return [
        sources for sources in combinations(ordinary, 6)
        if (sum(sources) - 2*target) % 15 == 0
        and len(set(sources) | {ordinary[i] for i in sources}) == 12
    ]


def centered_orbits(sources):
    return sorted({
        min(tuple(sorted((sign*i + shift) % 15 for i in choice))
            for sign in (1, -1) for shift in (0, 5, 10))
        for choice in sources
    })


def normalized_family(x, y, u, v):
    def rotate(point):
        return Matrix((point[2], point[0], point[1]))

    def rotate_reflect(point):
        return Matrix((point[1], point[0], point[2]))

    p1 = Matrix((1 + x, 1 + y, 1 - x - y))
    p2 = Matrix((1 + u, 1 + v, 1 - u - v))
    first = [Matrix((0, 1, -1)), p1, p2, rotate_reflect(p2), rotate_reflect(p1)]
    return first + [rotate(p) for p in first] + [rotate(rotate(p)) for p in first]


def verify_real_family(points, choice, substitution, field):
    points = [normalize(tuple(field.from_sympy(expand(c.subs(substitution))) for c in row)) for row in points]
    determined, ordinary, triples = data_for(points)
    expected = {t for t in combinations(range(15), 3) if sum(t) % 15 == 0}
    assert len(set(points)) == 15 and max(map(len, determined.values())) == 3
    assert {tuple(sorted(determined[line])) for line in triples} == expected
    tangent_lines = [normalize(cross(points[i], points[-2*i % 15])) for i in choice]
    assert set(tangent_lines) <= set(ordinary)
    center = normalize(cross(*tangent_lines[:2]))
    assert center not in points and all(not dot(line, center) for line in tangent_lines)
    summary = one_extension(field, points + [center])
    summary["maximizing_point_count"] = len(summary.pop("maximizing_points"))
    return summary


def main():
    x, y, u, v, inverse = symbols("x y u v inverse")
    points = normalized_family(x, y, u, v)
    equations = [expand(points[a].dot(points[b].cross(points[c])) / 3) for a,b,c in ((1, 2, 12), (1, 3, 11))]
    family = groebner(equations, x, y, u, v, domain=QQ)
    for a,b,c in combinations(range(15), 3):
        if (a + b + c) % 15 == 0:
            assert family.reduce(expand(points[a].dot(points[b].cross(points[c]))))[1] == 0
    lines = {i: points[i].cross(points[-2*i % 15]) for i in range(15)}
    separation = (x-y)*(2*x+y)*(x+2*y)*(u-v)*(2*u+v)*(u+2*v)
    reports = []
    for choice in centered_orbits(tangent_sources(0)):
        center = lines[choice[0]].cross(lines[choice[1]])
        concurrence = [expand(center.dot(lines[i])) for i in choice[2:]]
        for chart, variables in (({x: 1}, (y, u, v)), ({x: 0, y: 1}, (u, v))):
            constraints = [expr.subs(chart) for expr in equations + concurrence]
            constraints.append(inverse * separation.subs(chart) - 1)
            saturated = groebner(constraints, inverse, *variables, domain=QQ)
            elimination = [expr for expr in saturated.exprs if not expr.has(inverse)]
            result = {"sources": choice, "chart": str(chart), "basis": list(map(str, elimination)), "factors": []}
            reports.append(result)
            if elimination == [1]:
                continue
            assert chart == {x: 1}
            polynomial, = [expr for expr in elimination if expr.free_symbols == {v}]
            y_value = saturated.reduce(y)[1]
            u_value = saturated.reduce(u)[1]
            assert (y_value.free_symbols | u_value.free_symbols) <= {v}
            for factor, multiplicity in factor_list(polynomial, v)[1]:
                real_count = len(Poly(factor, v).intervals())
                record = {"factor": str(factor), "multiplicity": multiplicity, "real_roots": real_count}
                result["factors"].append(record)
                if real_count:
                    root = CRootOf(factor, 0)
                    field = QQ.algebraic_field(root)
                    substitution = {x: 1, v: root, y: y_value.subs(v, root), u: u_value.subs(v, root)}
                    record["configuration"] = verify_real_family(points, choice, substitution, field)
    print(json.dumps({
        "matching_counts": {target: len(tangent_sources(target)) for target in (0, 1, 2)},
        "charts": reports,
    }, indent=2))


if __name__ == "__main__":
    main()
