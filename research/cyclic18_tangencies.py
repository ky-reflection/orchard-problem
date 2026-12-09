"""Find six concurrent ordinary lines in the centered cyclic 18-point family."""

from collections import defaultdict
from itertools import combinations
import json

from sympy import Matrix, QQ, expand, groebner, symbols


def rotate(point):
    return Matrix((point[2], point[0], point[1]))


def reflect(point):
    return Matrix((point[0], point[2], point[1]))


def orbit_representatives(pairs):
    matchings = [
        choice for choice in combinations(pairs, 6)
        if len({point for pair in choice for point in pair}) == 12
    ]

    def relabel(choice, shift, sign):
        return tuple(sorted(tuple(sorted((sign * point + shift) % 18 for point in pair)) for pair in choice))

    representatives = {
        min(relabel(choice, shift, sign) for shift in (0, 6, 12) for sign in (1, -1))
        for choice in matchings
    }
    return len(matchings), sorted(representatives)


def centered_model():
    x, y = symbols("x y")
    z = 3 - x - y
    d = x*x + x*y - 3*x + y*y - 3*y
    u = -3*x*y
    v = 3*x*(x + y - 3)
    p1 = Matrix((x, y, z))
    p2 = Matrix((u, v, 3*d - u - v))
    first = [Matrix((0, 1, -1)), p1, p2, Matrix((0, 0, 1)), rotate(reflect(p2)), rotate(reflect(p1))]
    points = first + [rotate(p) for p in first] + [rotate(rotate(p)) for p in first]
    family = (
        x**4 + 2*x**3*y - 9*x**3 + 3*x*x*y*y - 21*x*x*y + 27*x*x
        + 2*x*y**3 - 12*x*y*y + 36*x*y - 27*x + y**4 - 3*y**3
    )
    # A zero coordinate would place p1 on a line with three known points.
    # Equal coordinates would make a conjugate of the reflection fix p1,
    # contradicting the six distinct labels in its dihedral orbit.
    nonzero = expand(d*x*y*z*(x-y)*(x-z)*(y-z))
    return x, y, points, family, nonzero


def main():
    x, y, points, family, nonzero = centered_model()
    inverse = symbols("inverse")
    # Three known collinearities give the two linear coordinates of p2 and
    # the quartic. Check every required zero-sum triple in the quotient.
    family_ideal = groebner([family], x, y, domain=QQ)
    for i, j, k in combinations(range(18), 3):
        if (i + j + k) % 18 == 0:
            determinant = expand(points[i].dot(points[j].cross(points[k])))
            assert family_ideal.reduce(determinant)[1] == 0

    pairs = sorted({tuple(sorted((i, -2*i % 18))) for i in range(18) if 3*i % 18 != 0})
    lines = {pair: points[pair[0]].cross(points[pair[1]]) for pair in pairs}
    count, reps = orbit_representatives(pairs)
    ideal_groups = defaultdict(list)
    for match in reps:
        a, b, *remaining = match
        center = lines[a].cross(lines[b])
        determinants = [expand(center.dot(lines[other])) for other in remaining]
        basis = groebner([family, *determinants], x, y, domain=QQ)
        power = basis.reduce(nonzero)[1]
        exponent = 1
        while power and exponent < 10:
            power = basis.reduce(expand(power*nonzero))[1]
            exponent += 1
        if not power:
            ideal_groups[("1",)].append({"matching": match, "excluded_by_power": exponent})
            continue
        saturated = groebner([*basis.exprs, inverse*nonzero-1], inverse, x, y, domain=QQ)
        elimination = tuple(str(polynomial) for polynomial in saturated.exprs if not polynomial.has(inverse))
        ideal_groups[elimination].append({"matching": match})

    print(json.dumps({
        "matching_count": count,
        "orbit_count": len(reps),
        "families": [{"basis": basis, "representatives": cases} for basis, cases in ideal_groups.items()],
    }, indent=2))


if __name__ == "__main__":
    main()
