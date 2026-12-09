"""Generate six-diagonal inputs and verify their abstract incidence models."""

import argparse
from csv import DictReader
import gzip
from itertools import combinations, permutations, product
from pathlib import Path

from grid_direction_symmetry import axis_matchings, read_matching


def intersection(third, a, b, c, d):
    value = third[a][b]
    return value if value == third[c][d] else -1


def contradicts_axis(third, sides, used):
    if min(sides) >= 0 and len(set(sides)) == 3 and used.isdisjoint(sides):
        a, b, c = sides
        return third[a][b] != c
    return False


def pappus_violations(third, triples):
    for (a, b, c), right in combinations(triples, 2):
        used = {a, b, c, *right}
        if len(used) != 6:
            continue
        for x, y, z in permutations(right):
            ab = intersection(third, a, y, b, x)
            if ab < 0:
                continue
            ac = intersection(third, a, z, c, x)
            if ac < 0:
                continue
            bc = intersection(third, b, z, c, y)
            sides = (ab, ac, bc)
            if contradicts_axis(third, sides, used):
                yield (a, b, c), (x, y, z), sides, third[ab][ac]


def check_pappus(third, triples):
    if next(pappus_violations(third, triples), None) is not None:
        raise ValueError("A required collinearity is missing")


def desargues_violations(third):
    for center in range(len(third)):
        rays = [(a, b) for a, b in enumerate(third[center]) if a < b]
        for first, second, last in combinations(rays, 3):
            a, x = first
            used = {center, *first, *second, *last}
            for flip_b, flip_c in product((0, 1), repeat=2):
                b, y = second[flip_b], second[1 - flip_b]
                c, z = last[flip_c], last[1 - flip_c]
                if third[a][b] == c or third[x][y] == z:
                    continue
                ab = intersection(third, a, b, x, y)
                if ab < 0:
                    continue
                ac = intersection(third, a, c, x, z)
                if ac < 0:
                    continue
                bc = intersection(third, b, c, y, z)
                sides = (ab, ac, bc)
                if contradicts_axis(third, sides, used):
                    yield center, (a, b, c), (x, y, z), sides, third[ab][ac]


def check_desargues(third):
    if next(desargues_violations(third), None) is not None:
        raise ValueError("A required collinearity is missing")


def verify(cycles, mates, model):
    triples = [(14, 15, 16)]
    for infinity, pairing in enumerate((*axis_matchings(cycles), mates), 14):
        triples.extend((a, b, infinity) for a, b in enumerate(pairing) if a < b)
    finite = [tuple(map(int, t.split("-"))) for t in model["model_triples"].split("|")]
    if len(finite) != 21 or any(len(t) != 3 or not (0 <= t[0] < t[1] < t[2] < 14) for t in finite):
        raise ValueError("Invalid finite triple list")
    triples.extend(finite)
    third = [[-1] * 17 for _ in range(17)]
    for a, b, c in triples:
        for i, j, k in ((a, b, c), (a, c, b), (b, c, a)):
            if third[i][j] != -1:
                raise ValueError("A pair belongs to two triples")
            third[i][j] = third[j][i] = k
    saturated = {i for i in range(17) if third[i].count(-1) == 1}
    expected = {i for i in range(14) if int(model["model_saturated"]) & (1 << i)} | {14, 15}
    if saturated != expected or len(saturated) not in (7, 8):
        raise ValueError("The advertised ordinary degree zero points are incorrect")
    if any(saturated.issuperset(triple) for triple in triples):
        raise ValueError("The model contains a saturated triple")
    if {a for a in range(16) if third[a][16] == -1} != {a for a, mate in enumerate(mates) if mate == -1}:
        raise ValueError("The ordinary lines through the diagonal point are incorrect")
    check_pappus(third, triples)
    check_desargues(third)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbits", type=Path)
    parser.add_argument("--verify", type=Path, help="check a complete witness census")
    args = parser.parse_args()
    with args.orbits.open() as stream:
        classes = {i: read_matching(row) for i, row in enumerate(DictReader(stream)) if row["eligible_42"] == "1"}
    if args.verify is None:
        for i, (cycles, mates) in classes.items():
            print(i, len(cycles), *cycles, *mates)
        return
    opener = gzip.open if args.verify.suffix == ".gz" else open
    with opener(args.verify, "rt") as stream:
        for row in DictReader(stream):
            orbit = int(row["orbit"])
            if row["status"] != "model":
                raise ValueError(f"Orbit {orbit} is missing a model")
            try:
                verify(*classes.pop(orbit), row)
            except ValueError as error:
                raise ValueError(f"Orbit {orbit}: {error}") from error
    if classes:
        raise ValueError("The witness file did not cover every eligible class")
    print("Verified pair coverage, saturation, Pappus and Desargues for all six-diagonal models.")


if __name__ == "__main__":
    main()
