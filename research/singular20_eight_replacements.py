"""Exclude 58 lines when a closed acnodal 20-point coset retains twelve points."""

from collections import Counter, defaultdict
from itertools import combinations
from typing import NamedTuple

from classical_extensions import cross
from sympy import isprime


PRIME = 1_000_000_021
ROOT = 320_560_990
COSET_SIZE = 20
TRIPLES = {
    sum(1 << i for i in triple)
    for triple in combinations(range(COSET_SIZE), 3)
    if sum(triple) % COSET_SIZE == 0
}


class Candidate(NamedTuple):
    point: tuple[int, int, int]
    first_points: int
    second_points: int
    lines: int


def normalize(vector):
    reduced = tuple(value % PRIME for value in vector)
    divisor = pow(next(value for value in reduced if value), -1, PRIME)
    return tuple(value * divisor % PRIME for value in reduced)


def modular_coset(shift):
    imaginary_unit = pow(ROOT, 15, PRIME)
    half = pow(2, -1, PRIME)
    inverse_twice_i = pow(2 * imaginary_unit, -1, PRIME)
    points = []
    for i in range(COSET_SIZE):
        parameter = pow(ROOT, 3 * i + 20 * shift, PRIME)
        if parameter == 1:
            points.append((0, 1, 0))
            continue
        inverse = pow(parameter, -1, PRIME)
        real = (parameter + inverse) * half % PRIME
        imaginary = (parameter - inverse) * inverse_twice_i % PRIME
        u = 1 - real
        points.append(normalize((2 * u, 2 * imaginary, u * u)))
    return points


def outside_candidates(points):
    old_lines = defaultdict(int)
    for i, j in combinations(range(COSET_SIZE), 2):
        line = normalize(cross(points[i], points[j]))
        old_lines[line] |= (1 << i) | (1 << j)
    if (Counter(mask.bit_count() for mask in old_lines.values()) != {2: 19, 3: 57}
            or {mask for mask in old_lines.values() if mask.bit_count() == 3} != TRIPLES):
        raise RuntimeError("The modular coset does not preserve the original line incidences")

    candidates = []
    for first, second in combinations(enumerate(old_lines.items()), 2):
        i, (first_line, first_points) = first
        j, (second_line, second_points) = second
        if not first_points & second_points:
            point = normalize(cross(first_line, second_line))
            candidates.append(Candidate(point, first_points, second_points, (1 << i) | (1 << j)))
    if len(candidates) != 1860 or len(set(points) | {candidate.point for candidate in candidates}) != 1880:
        raise RuntimeError("The modular reduction identifies distinct coset or intersection points")
    return candidates


def pencil_neighbors(points, candidates):
    neighbors = [[0] * COSET_SIZE for _ in candidates]
    for label, point in enumerate(points):
        pencils = defaultdict(int)
        bearings = {}
        for i, candidate in enumerate(candidates):
            if (candidate.first_points | candidate.second_points) & (1 << label):
                continue
            line = normalize(cross(point, candidate.point))
            pencils[line] |= 1 << i
            bearings[i] = line
        for i, line in bearings.items():
            neighbors[i][label] = pencils[line] ^ (1 << i)

    for pencils in neighbors:
        seen = 0
        for pencil in pencils:
            if seen & pencil:
                raise RuntimeError("A candidate pair has multiple possible retained labels")
            seen |= pencil
    return neighbors


def possible_saturated_set(candidates, eligible, labels, pencils, count, missing_limit):
    adjacency = {}
    for i in eligible:
        neighbors = 0
        for label in labels:
            neighbors |= pencils[i][label]
        adjacency[i] = neighbors

    def missing_pairs(chosen, chosen_mask):
        seen = 0
        total = 0
        for i in chosen:
            total += (seen & ~adjacency[i]).bit_count()
            seen |= 1 << i

        # At a fixed retained point each modular pencil group can supply a matching.
        for label in labels:
            remaining = chosen_mask
            for i in chosen:
                if remaining & (1 << i):
                    group = remaining & pencils[i][label]
                    size = group.bit_count() + 1
                    remaining &= ~group
                    total += size * (size - 1) // 2 - size // 2
        return total

    def search(available, chosen, chosen_mask, needed):
        if not needed:
            return True
        for offset, i in enumerate(available):
            if len(available) - offset < needed:
                break
            extended = chosen + (i,)
            extended_mask = chosen_mask | (1 << i)
            missing = missing_pairs(extended, extended_mask)
            if missing > missing_limit:
                continue
            remaining = [
                j for j in available[offset + 1:]
                if not candidates[i].lines & candidates[j].lines
                and (extended_mask & ~adjacency[j]).bit_count() <= missing_limit - missing
            ]
            if search(remaining, extended, extended_mask, needed - 1):
                return True
        return False

    return search(eligible, (), 0, count)


def verify():
    if not isprime(PRIME):
        raise RuntimeError("The modulus must be prime")
    if pow(ROOT, 60, PRIME) != 1 or any(pow(ROOT, 60 // factor, PRIME) == 1 for factor in (2, 3, 5)):
        raise RuntimeError("The modular root does not have order sixty")
    retained_sets = []
    total = 0
    for labels in combinations(range(COSET_SIZE), 12):
        total += 1
        mask = sum(1 << i for i in labels)
        triples = sum(triple & mask == triple for triple in TRIPLES)
        if triples >= 14:
            retained_sets.append((labels, mask, triples))
    if total != 125_970 or Counter(triples for _, _, triples in retained_sets) != {14: 1644, 15: 122, 17: 2}:
        raise RuntimeError("Unexpected coverage of twelve-point subsets")

    for shift in range(3):
        points = modular_coset(shift)
        candidates = outside_candidates(points)
        pencils = pencil_neighbors(points, candidates)
        checked = Counter()
        for labels, mask, triples in retained_sets:
            eligible = [
                i for i, candidate in enumerate(candidates)
                if (mask & candidate.first_points).bit_count() == 2
                and (mask & candidate.second_points).bit_count() == 2
            ]
            for count in range(22 - triples, 9):
                spare = triples + count - 22
                if possible_saturated_set(candidates, eligible, labels, pencils, count, spare + spare // 2):
                    raise RuntimeError(
                        f"Unresolved configuration at shift {shift} for {labels} and {count} saturated points"
                    )
                checked[triples, count] += 1
        print(f"Shift {shift}: {total:,} retained subsets, {sum(checked.values()):,} graph cases excluded", flush=True)


if __name__ == "__main__":
    verify()
