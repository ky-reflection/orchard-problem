"""Compile small forbidden configurations through a fixed axis point."""

from collections import Counter, defaultdict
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


def closed_axis_cycles(graph, variables, axis, rays, *, degree_three_complete=False):
    edges = graph.get("edges", ())
    if graph["vertices"] != 20 or len(edges) != 16 or len(rays) != 9:
        return
    neighbors = defaultdict(list)
    for first, second in edges:
        neighbors[first].append(second)
        neighbors[second].append(first)
    if len(neighbors[axis]) != 1:
        return

    hub, = neighbors[axis]
    for sibling in neighbors[hub]:
        if sibling == axis or len(neighbors[sibling]) != 1:
            continue
        infinity_ray = next(ray for ray in rays if sibling in ray)
        last, = (point for point in infinity_ray if point != sibling)
        if len(neighbors[last]) not in (1, 3):
            continue
        finite_rays = [ray for ray in rays if ray != infinity_ray]

        def cycles(length):
            for indices in combinations(range(len(finite_rays)), length):
                rows = [finite_rays[i] for i in indices]
                orientations = product((0, 1), repeat=length)
                if length == 2:
                    # Reversing both choices gives the same two triples.
                    orientations = ((0, last_choice) for last_choice in (0, 1))
                for choices in orientations:
                    pairs = zip(
                        (ray[bit] for ray, bit in zip(rows, choices)),
                        (ray[1 - bit] for ray, bit in zip(rows[1:] + rows[:1], choices[1:] + choices[:1])),
                    )
                    triples = [tuple(sorted((sibling, a, b))) for a, b in pairs]
                    if all(triple in variables for triple in triples):
                        yield sum(1 << i for i in indices), tuple(-variables[t] for t in triples)

        twos, threes = list(cycles(2)), list(cycles(3))
        if len(neighbors[last]) == 3:
            for (first_mask, first), (second_mask, second) in combinations(twos, 2):
                if first_mask & second_mask == 0:
                    yield tuple(sorted((*first, *second)))
        if degree_three_complete and len(neighbors[last]) == 3:
            # A 3-cycle leaves five rows. Their only partitions into cycles
            # of length at least two are 5 and 2+3, both now excluded.
            yield from (tuple(sorted(third)) for _, third in threes)
        else:
            for first_mask, first in twos:
                for second_mask, second in threes:
                    if first_mask & second_mask == 0:
                        yield tuple(sorted((*first, *second)))
        for (first_mask, first), (second_mask, second), (third_mask, third) in combinations(twos, 3):
            if (first_mask | second_mask | third_mask).bit_count() == 6:
                yield tuple(sorted((*first, *second, *third)))


def axis_clauses(graph, variables, fixed, *, closed_charts=False, degree_three_complete=False):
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
    if closed_charts:
        for clause in closed_axis_cycles(graph, variables, axis, rays, degree_three_complete=degree_three_complete):
            clauses[clause] = "degree_three_cycle" if len(clause) == 3 else "same_neighbor_chart"
    return list(clauses), dict(Counter(clauses.values()))
