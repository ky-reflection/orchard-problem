"""Quotient the six-diagonal search by grid relabeling and axis exchange."""

import argparse
from csv import DictReader, writer
from pathlib import Path

from grid_direction_symmetry import axis_matchings, cells_for, color_preserving_generators, read_matching, relabel


def axis_exchange(cycles):
    cells = cells_for(cycles)
    index = {cell: i for i, cell in enumerate(cells)}
    image = []
    first = 0
    for length in cycles:
        last = first + length
        image.extend(index[first + (first - y) % length, first + (first - x) % length]
                     for x, y in cells if first <= x < last)
        first = last
    permutation = tuple(image)
    a, b = axis_matchings(cycles)
    assert relabel(a, permutation) == b and relabel(b, permutation) == a
    return permutation


def packed_rows(path, cycles):
    with path.open() as stream:
        for row in DictReader(stream):
            support, mates = read_matching(row)
            if support != cycles or mates.count(-1) != 2:
                raise ValueError("The input must contain six-diagonal matchings on the specified support")
            yield bytes(m + 1 for m in mates)


def orbits(universe, excluded, cycles):
    generators = (*color_preserving_generators(cycles), axis_exchange(cycles))

    def move(mates, image):
        transformed = bytearray(14)
        for i, partner in enumerate(mates):
            if partner:
                transformed[image[i]] = image[partner - 1] + 1
        return bytes(transformed)

    if not excluded <= universe:
        raise ValueError("The exclusion list contains a matching outside the linear universe")
    remaining = set(universe)
    for seed in sorted(universe):
        if seed not in remaining:
            continue
        remaining.remove(seed)
        orbit = [seed]
        for mates in orbit:
            for image in generators:
                neighbor = move(mates, image)
                if neighbor not in universe:
                    raise ValueError("The linear universe is not invariant under the grid symmetries")
                if neighbor in remaining:
                    remaining.remove(neighbor)
                    orbit.append(neighbor)
        already_excluded = sum(mates in excluded for mates in orbit)
        yield tuple(m - 1 for m in seed), len(orbit), already_excluded


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cycles")
    parser.add_argument("universe", type=Path)
    parser.add_argument("exclusions", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    cycles = tuple(map(int, args.cycles.split("+")))
    universe = set(packed_rows(args.universe, cycles))
    excluded = set(packed_rows(args.exclusions, cycles))
    count = retained = labeled = additional = 0
    with args.output.open("w") as stream:
        output = writer(stream, lineterminator="\n")
        output.writerow(("cycles", "orbit_size", "order_filter_excluded", "eligible_42",
                         *(f"mate_{i}" for i in range(14))))
        for mates, size, filtered in orbits(universe, excluded, cycles):
            count += 1
            retained += filtered == 0
            labeled += size
            additional += size - filtered if filtered else 0
            output.writerow((args.cycles, size, filtered, int(filtered == 0), *mates))
    assert labeled == len(universe)
    print(args.cycles, len(universe), len(excluded), additional, count, retained, sep=",")


if __name__ == "__main__":
    main()
