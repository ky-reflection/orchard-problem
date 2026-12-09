"""Check additive identities when projected distances have a two-dimensional log kernel."""

import argparse
from itertools import combinations
import json
from math import gcd
from pathlib import Path

from flint import fmpz_mat

from grid_log_distances import distance_system


def additive_triples(distances):
    indices = {distance: i for i, distance in enumerate(distances)}
    for axis in range(3):
        ranks = sorted({end for k, a, b in distances if k == axis for end in (a, b)})
        for a, b, c in combinations(ranks, 3):
            yield tuple(indices[axis, x, y] for x, y in ((a, b), (a, c), (b, c)))


def gaps(exponents, triangle, sign):
    a, b, c = sorted(sign * exponents[i] for i in triangle)
    return c - b, c - a


def contradiction(exponents, triangles, sign):
    ordered = sorted((gaps(exponents, triangle, sign), triangle) for triangle in triangles)
    if ordered[0][0][0] == 0:
        return [ordered[0][1]]
    # Sorting by the first gap leaves only the second gap to compare.
    previous, anchor = ordered[0]
    for current, triangle in ordered[1:]:
        if previous[1] <= current[1] and previous != current:
            return [anchor, triangle]
        if current[1] < previous[1]:
            previous, anchor = current, triangle
    return None


def matrix_for(rows, width):
    return fmpz_mat([[row.get(i, 0) for i in range(width)] for row in rows])


def obstruction(triples, infinity, size):
    distances, rows = distance_system(triples, infinity, size)
    kernel, dimension = matrix_for(rows, len(distances)).nullspace()
    if dimension != 2:
        return None
    for i in range(dimension):
        exponents = [int(kernel[j, i] - kernel[0, i]) for j in range(len(distances))]
        divisor = gcd(*exponents)
        if divisor:
            exponents = [value // divisor for value in exponents]
            break
    triangles = tuple(additive_triples(distances))
    witnesses = [contradiction(exponents, triangles, sign) for sign in (1, -1)]
    if all(witnesses):
        return dict(exponents=exponents, witnesses=witnesses)
    return None


def verify(triples, infinity, size, proof):
    distances, rows = distance_system(triples, infinity, size)
    exponents = proof["exponents"]
    if len(exponents) != len(distances) or any(type(e) is not int for e in exponents) or len(set(exponents)) < 2:
        raise ValueError("Expected a nonconstant integer log-distance vector")
    if (any(sum(row.values()) or sum(exponents[i] * c for i, c in row.items()) for row in rows)
            or matrix_for(rows, len(distances)).rank() != len(distances) - 2):
        raise ValueError("The prescribed affine span does not equal the log-distance kernel")
    triangles = set(additive_triples(distances))
    if len(proof["witnesses"]) != 2:
        raise ValueError("Both signs of the log parameter require a contradiction")
    for sign, witness in zip((1, -1), proof["witnesses"]):
        if len(witness) not in (1, 2) or any(tuple(t) not in triangles for t in witness):
            raise ValueError("Each witness must use the distances on projected triangles")
        if len(witness) == 1:
            if gaps(exponents, witness[0], sign)[0] != 0:
                raise ValueError("The largest distance is not repeated")
        else:
            shorter, longer = (gaps(exponents, t, sign) for t in witness)
            if shorter == longer or any(a > b for a, b in zip(shorter, longer)):
                raise ValueError("The equation with larger gaps need not give a smaller sum")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", type=Path)
    args = parser.parse_args()
    count = 0
    with args.certificates.open() as stream:
        for line in stream:
            record = json.loads(line)
            verify(tuple(map(tuple, record["triples"])), tuple(record["infinity"]), record["vertices"], record["proof"])
            count += 1
    print(f"Verified {count} log-distance additivity certificates")


if __name__ == "__main__":
    main()
