"""Check outside concurrences in the closed 20-point cosets of the acnodal cubic."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations
import json

from sympy import CRootOf, QQ, sqrt, symbols

from classical_extensions import cross, lines


def normalize(vector, reverse):
    coordinates = vector[::-1] if reverse else vector
    divisor = next(value for value in coordinates if value)
    return tuple(value / divisor for value in vector)


def cosets():
    phi = symbols("phi")
    root = CRootOf(phi**4 - 5*phi**2 + 5, 3)
    field = QQ.algebraic_field(root, sqrt(3))
    c = field.from_sympy(root)/2
    s = field.from_sympy((2*root**2 - 6)/4)
    half = field.one/2
    height = field.from_sympy(sqrt(3)/2)
    assert c*c + s*s == field.one
    for shift, (x, y) in enumerate(((field.one, field.zero), (-half, height), (-half, -height))):
        start = (x, y)
        points = []
        for _ in range(20):
            u = field.one - x
            points.append((2*u, 2*y, u*u) if u else (field.zero, field.one, field.zero))
            x, y = x*c - y*s, x*s + y*c
        assert (x, y) == start
        yield shift, points


def count_concurrences(points, reverse):
    determined = lines(points)
    by_size = Counter(map(len, determined.values()))
    expected = {triple for triple in combinations(range(20), 3) if sum(triple) % 20 == 0}
    exact = {tuple(sorted(group)) for group in determined.values() if len(group) == 3}
    assert exact == expected and by_size == {2: 19, 3: 57}
    original = {normalize(point, reverse) for point in points}
    assert len(original) == 20
    outside = defaultdict(set)
    for (i, a), (j, b) in combinations(enumerate(determined), 2):
        point = normalize(cross(a, b), reverse)
        if point not in original:
            outside[point].update((i, j))
    return dict(ordinary=by_size[2], triples=by_size[3],
                outside_multiplicities=dict(sorted(Counter(map(len, outside.values())).items())))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reverse-pivot", action="store_true",
                        help="normalize intersections by the last nonzero coordinate")
    args = parser.parse_args()
    result = [dict(shift=shift, **count_concurrences(points, args.reverse_pivot))
              for shift, points in cosets()]
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
