"""Enumerate the necessary six-tangent matchings for 16-point cubic subgroups."""

from itertools import combinations, product
import json


def six_matchings(modulus, component_count):
    points = list(product(range(modulus), range(component_count)))
    tangents = {}
    for x, y in points:
        source = (x, y)
        third = (-2*x % modulus, -2*y % component_count)
        if source != third:
            tangents[source] = third
    return [
        sources for sources in combinations(tangents, 6)
        if sum(x for x, _ in sources) % modulus == 0
        and sum(y for _, y in sources) % component_count == 0
        and len(set(sources) | {tangents[point] for point in sources}) == 12
    ]


if __name__ == "__main__":
    print(json.dumps([
        {"group": [m, c], "six_tangent_matchings": six_matchings(m, c)}
        for m, c in ((16, 1), (8, 2))
    ], indent=2))
