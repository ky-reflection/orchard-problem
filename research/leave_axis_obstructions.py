"""Compile small forbidden configurations through a fixed axis point."""

from collections import Counter
from itertools import combinations, permutations, product

from grid_same_neighbor import certified_twenty_chart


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


def shared_neighbor_pencils(graph, axis, rays):
    edges = graph.get("edges", ())
    if graph["vertices"] != 20 or len(edges) != 16 or len(rays) != 9:
        return
    neighbors = [set() for _ in range(graph["vertices"])]
    for first, second in edges:
        neighbors[first].add(second)
        neighbors[second].add(first)
    if len(neighbors[axis]) != 1:
        return

    hub, = neighbors[axis]
    for sibling in sorted(neighbors[hub]):
        if sibling == axis or len(neighbors[sibling]) != 1:
            continue
        infinity_ray = next(ray for ray in rays if sibling in ray)
        last, = (point for point in infinity_ray if point != sibling)
        if certified_twenty_chart(neighbors, hub, axis, sibling, last):
            yield sibling, len(neighbors[last]), [ray for ray in rays if ray != infinity_ray]


def ray_cycles(sibling, finite_rays, variables, length):
    for indices in combinations(range(len(finite_rays)), length):
        orders = (indices,)
        if length == 4:
            # Fix the starting ray and retain one orientation of each cycle.
            orders = ((indices[0], *tail) for tail in permutations(indices[1:]) if tail[0] < tail[-1])
        mask = sum(1 << i for i in indices)
        for order in orders:
            rows = [finite_rays[i] for i in order]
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
                    yield mask, tuple(-variables[t] for t in triples)


def closed_axis_cycles(graph, variables, axis, rays, *, degree_three_complete=False, degree_one_complete=False,
                       two_cycles_closed=False):
    for sibling, degree, finite_rays in shared_neighbor_pencils(graph, axis, rays):
        twos = list(ray_cycles(sibling, finite_rays, variables, 2))
        threes = list(ray_cycles(sibling, finite_rays, variables, 3))
        if degree == 3 or two_cycles_closed:
            for (first_mask, first), (second_mask, second) in combinations(twos, 2):
                if first_mask & second_mask == 0:
                    yield tuple(sorted((*first, *second)))
        if (degree_three_complete and degree == 3) or (degree_one_complete and degree == 1):
            # A 3-cycle leaves five rows. Their only partitions into cycles
            # of length at least two are 5 and 2+3, both now excluded.
            yield from (tuple(sorted(third)) for _, third in threes)
        else:
            for first_mask, first in twos:
                for second_mask, second in threes:
                    if first_mask & second_mask == 0:
                        yield tuple(sorted((*first, *second)))
        if not two_cycles_closed:
            for (first_mask, first), (second_mask, second), (third_mask, third) in combinations(twos, 3):
                if (first_mask | second_mask | third_mask).bit_count() == 6:
                    yield tuple(sorted((*first, *second, *third)))


def axis_clauses(graph, variables, fixed, *, closed_charts=False, degree_three_complete=False,
                 degree_one_complete=False, four_cycles_closed=False, two_cycles_closed=False):
    """Exclude these extensions once all triples through the first axis are fixed."""
    axis = graph.get("fixed_axis", graph["infinity_triple"][0])
    rays = [tuple(p for p in t if p != axis) for t in [graph["infinity_triple"], *fixed]]
    count = sum(map(len, rays))
    if any(len(ray) != 2 for ray in rays) or len({p for ray in rays for p in ray}) != count:
        raise ValueError("The fixed triples must give disjoint rays through the axis point")

    clauses = {}
    for kind, extension in extensions(graph["vertices"], axis, rays):
        if all(t in variables for t in extension):
            clauses[tuple(sorted(-variables[t] for t in extension))] = kind
    if closed_charts:
        short_cycle = "audited_three_cycle" if degree_one_complete else "degree_three_cycle"
        for clause in closed_axis_cycles(graph, variables, axis, rays, degree_three_complete=degree_three_complete,
                                         degree_one_complete=degree_one_complete, two_cycles_closed=two_cycles_closed):
            clauses[clause] = short_cycle if len(clause) == 3 else "same_neighbor_chart"
        if four_cycles_closed:
            # A 4-cycle leaves four rows. Both completions, 4 and 2+2, are excluded.
            for sibling, _, finite_rays in shared_neighbor_pencils(graph, axis, rays):
                for _, clause in ray_cycles(sibling, finite_rays, variables, 4):
                    clauses[tuple(sorted(clause))] = "four_cycle"
    return list(clauses), dict(Counter(clauses.values()))
