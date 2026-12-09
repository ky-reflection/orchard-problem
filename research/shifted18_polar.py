"""Count compatible six-tangent sets for an 18-point coset with no flex."""

from itertools import combinations
import json


def analyze(target):
    ordinary = [(i, (target - 2*i) % 18) for i in range(18) if (target - 3*i) % 18]
    pairings = []
    for edges in combinations(ordinary, 6):
        vertices = {point for edge in edges for point in edge}
        if len(vertices) != 12:
            continue
        # A conic section has sum zero in the smooth cubic group. The six
        # tangent sources therefore sum to twice the collinearity target.
        if (sum(source for source, _ in edges) - 2*target) % 18 != 0:
            continue
        pairings.append((set(edges), vertices))

    compatible = [
        ({"first": sorted(a), "second": sorted(b), "unused": sorted(set(range(18)) - u - v)})
        for (a, u), (b, v) in combinations(pairings, 2) if not a & b and len(u | v) < 18
    ]
    return {
        "target": target,
        "six_tangent_matchings_with_sum_condition": len(pairings),
        "edge_disjoint_pairs_with_common_unused_point": compatible,
    }


if __name__ == "__main__":
    print(json.dumps([analyze(target) for target in (1, 2)], indent=2))
