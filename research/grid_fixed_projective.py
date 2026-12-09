"""Compile Pappus and Desargues clauses using an already fixed line or pencil."""

from collections import defaultdict
from itertools import combinations, permutations, product


def fixed_projective_clauses(variables, fixed, infinity, all_fixed_pappus=False):
    through = defaultdict(set)
    for triple in variables:
        for a, b in combinations(triple, 2):
            third, = set(triple) - {a, b}
            through[a, b].add(third)

    def intersections(a, b, c, d):
        return through[tuple(sorted((a, b)))] & through[tuple(sorted((c, d)))]

    clauses = set()

    def add(premises, alternatives):
        required = {tuple(sorted(triple)) for triple in premises} - fixed
        conclusions = {tuple(sorted(triple)) for triple in alternatives} & variables.keys()
        if not (required & conclusions or fixed & conclusions):
            clauses.add(tuple(sorted({-variables[t] for t in required} | {variables[t] for t in conclusions})))

    bases = sorted(fixed) if all_fixed_pappus else [infinity]
    for a, b, c in bases:
        base = {a, b, c}
        for triple in variables:
            if not base.isdisjoint(triple):
                continue
            used = base.union(triple)
            for x, y, z in permutations(triple):
                first = intersections(a, y, b, x) - used
                middle = intersections(a, z, c, x) - used
                last = intersections(b, z, c, y) - used
                for u, v, w in product(first, middle, last):
                    if len({u, v, w}) == 3:
                        add((triple, (a, y, u), (b, x, u), (a, z, v), (c, x, v), (b, z, w), (c, y, w)),
                            ((u, v, w),))

    for center in infinity[:2]:
        rays = [tuple(point for point in triple if point != center)
                for triple in sorted(fixed) if center in triple]
        for first, middle, last in combinations(rays, 3):
            a, x = first
            for (b, y), (c, z) in product((middle, middle[::-1]), (last, last[::-1])):
                used = {center, a, b, c, x, y, z}
                if len(used) != 7:
                    continue
                ab = intersections(a, b, x, y) - used
                ac = intersections(a, c, x, z) - used
                bc = intersections(b, c, y, z) - used
                for u, v, w in product(ab, ac, bc):
                    if len({u, v, w}) == 3:
                        add(((a, b, u), (x, y, u), (a, c, v), (x, z, v), (b, c, w), (y, z, w)),
                            ((a, b, c), (x, y, z), (u, v, w)))
    return sorted(clauses)
