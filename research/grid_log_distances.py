"""Use collinearity to force equal distances within an affine projection."""

import argparse
from collections import defaultdict
from itertools import combinations
import json
from math import gcd
from pathlib import Path

from flint import fmpz_mat

from grid_leaf_chart import coordinates


def difference(*terms):
    row = defaultdict(int)
    for index, coefficient in terms:
        row[index] += coefficient
    return {i: v for i, v in row.items() if v}


def source_rows(triples, infinity, finite, rank):
    for a, b, c in triples:
        if {a, b, c} <= finite:
            point_pairs = ((a, b), (a, c), (b, c))
            for axis in (1, 2):
                for left, right in point_pairs[1:]:
                    yield (a, b, c), ((0, a, b, 1), (0, left, right, -1),
                                      (axis, a, b, -1), (axis, left, right, 1))
    for a, b in combinations(sorted(finite), 2):
        different = [axis for axis in range(3) if rank[axis][a] != rank[axis][b]]
        if len(different) == 2:
            first, second = different
            line = tuple(sorted((a, b, infinity[3 - first - second])))
            yield line, ((first, a, b, 1), (second, a, b, -1))


def distance_system(triples, infinity, vertices):
    finite = set(range(vertices)) - set(infinity)
    rank = [coordinates(triples, axis, finite) for axis in infinity]
    distances = [(axis, a, b) for axis in range(3) for a, b in combinations(range(9), 2)]
    indices = {d: i for i, d in enumerate(distances)}

    def distance(axis, a, b):
        lo, hi = sorted((rank[axis][a], rank[axis][b]))
        return indices[axis, lo, hi]

    rows = [difference(*((distance(axis, a, b), coefficient) for axis, a, b, coefficient in terms))
            for _, terms in source_rows(triples, infinity, finite, rank)]
    return distances, rows


def certificate_premises(triples, infinity, vertices, certificate):
    finite = set(range(vertices)) - set(infinity)
    rank = [coordinates(triples, axis, finite) for axis in infinity]
    rows = list(source_rows(triples, infinity, finite, rank))
    used = {source for proof in certificate["identities"] for source, coefficient in proof["terms"] if coefficient}
    required = {tuple(sorted(infinity))}
    labels = defaultdict(set)
    for source in used:
        line, terms = rows[source]
        required.add(line)
        for axis, a, b, _ in terms:
            labels[axis, rank[axis][a]].add(a)
            labels[axis, rank[axis][b]].add(b)
    for (axis, _), points in labels.items():
        if len(points) == 2:
            required.add(tuple(sorted((*points, infinity[axis]))))
    assert required <= set(triples)

    axis = certificate["axis"]
    representative = {r: min(labels[axis, r]) for r in {r for pair in certificate["pairs"] for r in pair}}
    representatives = sorted(representative.values())
    pairs = [tuple(sorted((representative[a], representative[b]))) for a, b in certificate["pairs"]]
    covered_pairs = {p for t in required for p in combinations(t, 2)}
    possible_ties = [tuple(sorted((a, b, infinity[axis]))) for a, b in combinations(representatives, 2)]
    absent = {tie for tie in possible_ties if covered_pairs.isdisjoint(combinations(tie, 2))}
    assert absent.isdisjoint(triples)
    return required, absent, pairs


def distance_shapes(distances, signatures):
    equal = defaultdict(list)
    for i, ((axis, a, b), signature) in enumerate(zip(distances, signatures)):
        equal[axis, signature].append((a, b, i))
    for (axis, _), edges in equal.items():
        neighbors = defaultdict(list)
        between = {}
        for a, b, index in edges:
            neighbors[a].append((b, index))
            neighbors[b].append((a, index))
            between[a, b] = index
        for center, adjacent in neighbors.items():
            for group in combinations(adjacent, 3):
                yield axis, "three-equal-distances", tuple(index for _, index in group)
            for (left, p), (right, q) in combinations(adjacent, 2):
                pair = tuple(sorted((left, right)))
                if center < pair[0] and pair in between:
                    yield axis, "equilateral", (p, q, between[pair])


def equality_basis(rows, width, priority):
    # Reduce all coordinate columns together. Two columns with equal
    # residuals differ by a linear combination of the source equations.
    size = len(rows)
    matrix = fmpz_mat([[rows[i].get(j, 0) for i in priority] + [int(j == k) for k in range(width)]
                       for j in range(width)])
    reduced, denominator, _ = matrix.rref()
    echelon = [list(map(int, row)) for row in reduced.tolist()]
    pivots = []
    for row in echelon:
        pivot = next((i for i in range(size) if row[i]), None)
        if pivot is None:
            break
        pivots.append(priority[pivot])
    rank = len(pivots)
    columns = list(zip(*(row[size:] for row in echelon)))
    return pivots, int(denominator), [c[:rank] for c in columns], [c[rank:] for c in columns]


def equal_distance_obstruction(triples, infinity, vertices):
    distances, rows = distance_system(triples, infinity, vertices)
    finite_rows = 4 * sum(set(infinity).isdisjoint(t) for t in triples)
    # The directional equalities cost no additional finite lines. Give
    # them first choice of pivots in the proof basis.
    priority = [*range(finite_rows, len(rows)), *range(finite_rows)]
    pivots, denominator, coefficients, signatures = equality_basis(rows, len(distances), priority)
    masks = {}

    def supports(a, b):
        pair = (min(a, b), max(a, b))
        if pair not in masks:
            mask = 0
            for i, x, y in zip(pivots, coefficients[a], coefficients[b]):
                if i < finite_rows and x != y:
                    mask |= 1 << (i // 4)
            masks[pair] = mask
        return masks[pair]

    best = None
    for axis, shape, selected in distance_shapes(distances, signatures):
        for a, b, c in (selected, (selected[1], selected[0], selected[2]),
                        (selected[2], selected[0], selected[1])):
            cost = (supports(a, b) | supports(a, c)).bit_count()
            if best is None or cost < best[0]:
                best = cost, axis, shape, (a, b, c)
    if best is None:
        return None

    _, axis, shape, selected = best
    proofs = []
    for index in selected[1:]:
        terms = [(i, x - y) for i, x, y in zip(pivots, coefficients[selected[0]], coefficients[index]) if x != y]
        scale = gcd(denominator, *(value for _, value in terms))
        proofs.append(dict(scale=denominator // scale, terms=[(i, v // scale) for i, v in terms]))
    certificate = dict(axis=axis, shape=shape, pairs=[distances[i][1:] for i in selected], identities=proofs)
    verify_equal_distances(triples, infinity, vertices, certificate)
    return certificate


def verify_equal_distances(triples, infinity, vertices, certificate):
    distances, rows = distance_system(triples, infinity, vertices)
    pairs = [tuple(pair) for pair in certificate["pairs"]]
    identities = certificate["identities"]
    if len(set(pairs)) != 3 or len(pairs) != 3 or len(identities) != 2:
        raise ValueError("A witness needs three different projected distances")
    common = set.intersection(*(set(pair) for pair in pairs))
    union = set.union(*(set(pair) for pair in pairs))
    shape = certificate["shape"]
    if not (shape == "three-equal-distances" and len(common) == 1 and len(union) == 4
            or shape == "equilateral" and len(union) == 3):
        raise ValueError("The equal distances do not contradict a real line")
    selected = [distances.index((certificate["axis"], *pair)) for pair in pairs]
    for index, proof in zip(selected[1:], identities):
        scale = proof["scale"]
        if type(scale) is not int or scale <= 0:
            raise ValueError("The identity scale must be a positive integer")
        entries = []
        for source, coefficient in proof["terms"]:
            if type(source) is not int or not 0 <= source < len(rows) or type(coefficient) is not int:
                raise ValueError("Invalid log-distance equation index or weight")
            entries.extend((d, coefficient * v) for d, v in rows[source].items())
        if difference(*entries) != {selected[0]: scale, index: -scale}:
            raise ValueError("The equations do not imply the claimed equal distances")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", type=Path, required=True)
    args = parser.parse_args()
    count = 0
    with args.verify.open() as stream:
        for line in stream:
            record = json.loads(line)
            triples = tuple(map(tuple, record["triples"]))
            infinity = tuple(record["infinity"])
            if len(triples) != 58 or infinity not in triples:
                raise ValueError("The record must specify 58 lines including the line at infinity")
            if any(len(t) != 3 or not 0 <= t[0] < t[1] < t[2] < 20 for t in triples):
                raise ValueError("Invalid triple labels")
            if len({pair for t in triples for pair in combinations(t, 2)}) != 174:
                raise ValueError("The record repeats a point pair")
            verify_equal_distances(triples, infinity, 20, record["certificate"])
            count += 1
    print(f"Verified {count} equal-distance contradictions by integer row combinations")


if __name__ == "__main__":
    main()
