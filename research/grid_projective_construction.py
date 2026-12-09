"""Reject real triple lists by constructing points from a projective frame and one extra point."""

from itertools import combinations

import sympy as sp

from classical_extensions import cross


FRAME = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1))


def intersection_steps(pairs, known):
    steps = []
    while True:
        before = known
        for point, rays in enumerate(pairs):
            if known & (1 << point):
                continue
            known_pairs = [pair for mask, pair in rays if known & mask == mask]
            if len(known_pairs) >= 2:
                first, second = known_pairs[:2]
                steps.append((point, first, second))
                known |= 1 << point
        if known == before:
            return steps if known.bit_count() == len(pairs) else None


def find_construction(triples, vertices, allow_plane=False):
    pairs = [[] for _ in range(vertices)]
    for triple in sorted(triples):
        for point in triple:
            pair = tuple(i for i in triple if i != point)
            pairs[point].append(((1 << pair[0]) | (1 << pair[1]), pair))

    for frame in combinations(range(vertices), 4):
        if any(t in triples for t in combinations(frame, 3)):
            continue
        frame_mask = sum(1 << i for i in frame)
        for extra, rays in enumerate(pairs):
            if frame_mask & (1 << extra):
                continue
            defining_pair = next((pair for mask, pair in rays if frame_mask & mask == mask), None)
            if defining_pair is None:
                continue
            steps = intersection_steps(pairs, frame_mask | (1 << extra))
            if steps is not None:
                return frame, extra, defining_pair, steps
    if allow_plane:
        for seed in combinations(range(vertices), 5):
            if any(t in triples for t in combinations(seed, 3)):
                continue
            steps = intersection_steps(pairs, sum(1 << i for i in seed))
            if steps is not None:
                return seed[:4], seed[4], None, steps
    return None


def polynomial_obstruction(triples, vertices, allow_plane=False):
    triples = {tuple(sorted(t)) for t in triples}
    construction = find_construction(triples, vertices, allow_plane)
    if construction is None:
        return None
    frame, extra, pair, steps = construction
    points = dict(zip(frame, FRAME))
    if pair is None:
        parameters = sp.symbols("s t")
        points[extra] = (1, *parameters)
    else:
        parameters = (sp.Symbol("t"),)
        a, b = pair
        points[extra] = tuple(x + parameters[0]*y for x, y in zip(points[a], points[b]))

    certificate = dict(frame=frame, extra=extra, seed_pair=pair, steps=steps)
    for point, (a, b), (c, d) in steps:
        coordinates = tuple(sp.Poly(value, *parameters, domain=sp.QQ)
                            for value in cross(cross(points[a], points[b]), cross(points[c], points[d])))
        divisor = coordinates[0].gcd(coordinates[1]).gcd(coordinates[2])
        if divisor.is_zero:
            return dict(certificate, zero_intersection=point)
        points[point] = tuple(value.exquo(divisor).as_expr() for value in coordinates)

    def determinant(triple):
        a, b, c = (points[i] for i in triple)
        return sp.Poly(sum(x*y for x, y in zip(a, cross(b, c))), *parameters, domain=sp.QQ)

    if pair is None:
        forbidden = list(combinations(sorted((*frame, extra)), 3))
        seed_product = sp.Poly(1, *parameters, domain=sp.QQ)
        for triple in forbidden:
            seed_product *= determinant(triple)
        required = {}
        for triple in sorted(triples):
            if not (value := determinant(triple)).is_zero:
                value = value.sqf_part().monic()
                # Every factor of a seed determinant is nonzero at an admissible seed.
                value = value.exquo(value.gcd(seed_product))
                if value.total_degree() == 0:
                    return dict(certificate, required=[triple], forbidden=forbidden, unit=True)
                required.setdefault(value.as_expr(), triple)
        basis = sp.groebner(required, *parameters, domain=sp.QQ)
        if list(basis) == [1]:
            return dict(certificate, required=list(required.values()), forbidden=forbidden, unit=True)
        product = basis.reduce(seed_product.as_expr())[1]
        remainder = product
        # A nonzero product of seed determinants cannot be nilpotent modulo the equations.
        for power in range(1, 6):
            if remainder == 0:
                return dict(certificate, required=list(required.values()), forbidden=forbidden,
                            seed_product_power=power)
            remainder = basis.reduce(remainder*product)[1]
        return None

    required = []
    common = sp.Poly(0, *parameters, domain=sp.QQ)
    for triple in sorted(triples):
        next_common = sp.gcd(common, determinant(triple))
        if next_common != common:
            required.append(triple)
            common = next_common
            if common.degree() == 0 or common.count_roots() == 0:
                return dict(certificate, required=required, forbidden=[])

    forbidden = []
    for triple in combinations(range(vertices), 3):
        if triple in triples:
            continue
        value = determinant(triple)
        if value.is_zero:
            return dict(certificate, required=[], forbidden=[triple])
        if common.is_zero:
            continue
        divisor = sp.gcd(common, value)
        if divisor.degree() > 0:
            forbidden.append(triple)
            while divisor.degree() > 0:
                common = common.exquo(divisor)
                divisor = sp.gcd(common, value)
            if common.degree() == 0 or common.count_roots() == 0:
                return dict(certificate, required=required, forbidden=forbidden)
    return None
