"""Compile small forbidden configurations through a fixed axis point."""

from collections import Counter
from itertools import combinations, product


BITS = tuple(product((0, 1), repeat=3))


def extensions(vertices, axis, pairs):
    """Yield the extra triples of a Fano plane or eight-point obstruction."""
    for rays in combinations(pairs, 3):
        points = {point for pair in rays for point in pair}
        for parity in (0, 1):
            yield "fano", tuple(tuple(sorted(pair[bit] for pair, bit in zip(rays, bits)))
                                for bits in BITS if sum(bits) % 2 == parity)
        for orientation in BITS:
            a, b, c = (pair[bit] for pair, bit in zip(rays, orientation))
            u, v, w = (pair[1 - bit] for pair, bit in zip(rays, orientation))
            transversals = (tuple(sorted((a, b, c))), tuple(sorted((u, v, w))))
            for other in range(vertices):
                if other == axis or other in points:
                    continue
                second_rays = (tuple(sorted((other, u, b))), tuple(sorted((other, v, c))),
                               tuple(sorted((other, w, a))))
                yield "eight_points", (*transversals, *second_rays)


def axis_clauses(graph, variables, fixed):
    """Exclude these extensions once all triples through the first axis are fixed."""
    axis = graph["infinity_triple"][0]
    rays = [tuple(p for p in t if p != axis) for t in [graph["infinity_triple"], *fixed]]
    count = sum(map(len, rays))
    if any(len(ray) != 2 for ray in rays) or len({p for ray in rays for p in ray}) != count:
        raise ValueError("The fixed triples must give disjoint rays through the axis point")

    clauses = {}
    for kind, extension in extensions(graph["vertices"], axis, rays):
        if all(t in variables for t in extension):
            clauses[tuple(sorted(-variables[t] for t in extension))] = kind
    return list(clauses), dict(Counter(clauses.values()))
