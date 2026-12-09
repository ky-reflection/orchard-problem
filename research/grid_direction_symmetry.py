"""Relabel the three directions of an excluded orchard grid."""

import argparse
from collections import defaultdict
from csv import DictReader, writer
from functools import cache
from itertools import combinations, permutations
from pathlib import Path


def supports(total, least=2):
    if total == 0:
        yield ()
    for first in range(least, total + 1):
        for rest in supports(total - first, first):
            yield (first, *rest)


@cache
def cells_for(cycles):
    cells = []
    for length in cycles:
        first = len(cells) // 2
        for offset in range(length):
            cells.extend(((first + offset, first + offset), (first + offset, first + (offset + 1) % length)))
    return tuple(cells)


@cache
def axis_matchings(cycles):
    cells = cells_for(cycles)
    return tuple(
        tuple(next(j for j, other in enumerate(cells) if j != i and other[axis] == cell[axis])
              for i, cell in enumerate(cells))
        for axis in (0, 1)
    )


def relabel(mates, image):
    out = [-1] * 14
    for i, j in enumerate(mates):
        if j >= 0:
            out[image[i]] = image[j]
    return tuple(out)


@cache
def color_preserving_generators(cycles):
    cells = cells_for(cycles)
    index = {cell: i for i, cell in enumerate(cells)}
    first = 0
    generators = []
    components = []
    for length in cycles:
        last = first + length
        components.append((first, length))
        rotation = []
        reflection = []
        for x, y in cells:
            if first <= x < last:
                rotation.append(index[first + (x - first + 1) % length, first + (y - first + 1) % length])
                reflection.append(index[first + (first - x) % length, first + (first - y + 1) % length])
            else:
                rotation.append(index[x, y])
                reflection.append(index[x, y])
        generators.extend((tuple(rotation), tuple(reflection)))
        first = last
    for (first, length), (other, other_length) in combinations(components, 2):
        if length == other_length:
            image = list(range(len(cells)))
            for offset in range(2 * length):
                i, j = 2 * first + offset, 2 * other + offset
                image[i], image[j] = j, i
            generators.append(tuple(image))
    return tuple(generators)


@cache
def axis_change(first, second, third):
    remaining = set(range(14))
    components = []
    while remaining:
        start = min(remaining)
        cycle = []
        point = start
        while True:
            other = first[point]
            cycle.extend((point, other))
            remaining.difference_update((point, other))
            point = second[other]
            if point == start:
                break
        components.append(tuple(cycle))
    components.sort(key=lambda c: (len(c), c))
    cycles = tuple(len(c) // 2 for c in components)
    image = [0] * 14
    for index, point in enumerate(p for component in components for p in component):
        image[point] = index
    return cycles, relabel(third, image)


def closure(rows, threshold):
    excluded = defaultdict(set)
    for cycles, mates, eligible_41 in rows:
        if threshold == 41 and eligible_41:
            continue
        directions = (*axis_matchings(cycles), mates)
        if -1 in mates:
            allowed = (directions, (directions[1], directions[0], directions[2]))
        else:
            allowed = permutations(directions)
        for order in allowed:
            new_cycles, new_mates = axis_change(*order)
            if new_mates in excluded[new_cycles]:
                continue
            pending = [new_mates]
            excluded[new_cycles].add(new_mates)
            for current in pending:
                for image in color_preserving_generators(new_cycles):
                    other = relabel(current, image)
                    if other not in excluded[new_cycles]:
                        pending.append(other)
                        excluded[new_cycles].add(other)
    return excluded


def read_matching(record):
    cycles = tuple(map(int, record["cycles"].split("+")))
    return cycles, tuple(int(record[f"mate_{i}"]) for i in range(14))


def seven_orbits(path, excluded_42, excluded_41):
    with path.open() as stream:
        universe = {read_matching(record) for record in DictReader(stream)}
    remaining = set(universe)
    while remaining:
        seed = min(remaining)
        remaining.remove(seed)
        orbit = [seed]
        eligibility = set()
        for cycles, mates in orbit:
            eligibility.add((mates not in excluded_42[cycles], mates not in excluded_41[cycles]))
            a, b = axis_matchings(cycles)
            neighbors = [
                (cycles, relabel(mates, image))
                for image in color_preserving_generators(cycles)
            ]
            neighbors.extend((axis_change(b, a, mates), axis_change(a, mates, b)))
            for other in neighbors:
                if other not in universe:
                    raise ValueError("The seven-pair universe is missing an equivalent matching")
                if other in remaining:
                    remaining.remove(other)
                    orbit.append(other)
        if len(eligibility) != 1:
            raise ValueError("The exclusion list is not closed under direction relabeling")
        yield seed, len(orbit), eligibility.pop()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exclusions", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--universe", type=Path, help="seven-pair universe from grid_orders")
    parser.add_argument("--orbits", type=Path, help="output for representatives of the seven-pair orbits")
    args = parser.parse_args()
    if (args.universe is None) != (args.orbits is None):
        parser.error("--universe and --orbits must be provided together")
    with args.exclusions.open() as stream:
        rows = [
            (*read_matching(row), row["eligible_41"] == "1")
            for row in DictReader(stream)
        ]
    for_two = closure(rows, 42)
    for_one = closure(rows, 41)
    with args.output.open("w") as stream:
        records = writer(stream, lineterminator="\n")
        records.writerow(("cycles", "singles", "eligible_41", *(f"mate_{i}" for i in range(14))))
        for cycles, matches in sorted(for_two.items()):
            for mates in sorted(matches):
                records.writerow(("+".join(map(str, cycles)), mates.count(-1), int(mates not in for_one[cycles]), *mates))
            assert for_one[cycles] <= matches
    if args.orbits is not None:
        with args.orbits.open("w") as stream:
            records = writer(stream, lineterminator="\n")
            records.writerow(("cycles", "orbit_size", "eligible_42", "eligible_41", *(f"mate_{i}" for i in range(14))))
            for (cycles, mates), size, (e42, e41) in seven_orbits(args.universe, for_two, for_one):
                records.writerow(("+".join(map(str, cycles)), size, int(e42), int(e41), *mates))
    print("cycles,singles,excluded_42,excluded_41")
    for cycles in sorted(for_two):
        for singles in (0, 2):
            print("+".join(map(str, cycles)), singles,
                  sum(mates.count(-1) == singles for mates in for_two[cycles]),
                  sum(mates.count(-1) == singles for mates in for_one[cycles]), sep=",")


if __name__ == "__main__":
    main()
