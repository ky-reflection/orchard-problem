"""Enumerate finite degree signatures for the common-neighbor charts."""

from collections import Counter
from csv import reader, writer
import argparse
from math import comb, factorial, prod
import sys

from grid_direction_symmetry import supports
from grid_six_direct_census import row_group, row_orbits
from leave20_noleaf import CASES, attach_leaves, hub_graphs


def degree_signatures(target=58):
    if target == 58:
        cases, size = CASES, 20
    elif target == 72:
        # Graphs without two leaves at a hub use the ordinary-pair chart.
        sequences = ((9,), (7, 3), (5, 5), (5, 3, 3), (3, 3, 3, 3))
        cases = ((ds, e) for ds in sequences for e in hub_graphs(ds))
        size = 22
    else:
        raise ValueError("No ordinary degree profiles for this target")
    signatures = set()
    for full_degrees, internal in cases:
        groups, edges, _ = attach_leaves(full_degrees, internal, size)
        vertices = set(range(size))
        neighbors = {p: set() for p in vertices}
        for a, b in edges:
            neighbors[a].add(b)
            neighbors[b].add(a)
        for hub, group in enumerate(groups):
            if full_degrees[hub] != max(full_degrees) or len(group) < 2:
                continue
            u, v = group[:2]
            other_hubs = len(full_degrees) - 1
            leaf_completion = comb(len(group), 2) > other_hubs * (len(group) // 2)
            for w in vertices - {u, v, hub}:
                skip = len(neighbors[w])
                if leaf_completion and skip != 1:
                    continue
                if skip not in (1, 3):
                    raise ValueError("This graph requires a third infinity point of higher degree")
                finite = vertices - {u, v, w}
                omitted = neighbors[w]
                degrees = {p: len(neighbors[p] & finite) for p in finite}
                limit = 5 if skip == 1 else 3
                large_hub = full_degrees[hub] == 9
                if not omitted <= finite or any(d > (7 if large_hub and p == hub else limit)
                                                for p, d in degrees.items()):
                    raise ValueError("This graph exceeds the finite degree cap")
                inactive = Counter(degrees[p] for p in omitted)
                active = Counter(degrees[p] for p in finite - omitted)
                if set(inactive) - {0, 2, 4, 6} or set(active) - {1, 3, 5, 7}:
                    raise ValueError("Finite ordinary degrees have the wrong parity")
                signatures.add((skip, degrees[hub], inactive[2], inactive[4], active[3], active[5]))
    return sorted(signatures)


def verify_degree_profiles(path, target=58):
    with path.open() as stream:
        actual = sorted(tuple(map(int, row)) for row in reader(stream))
    if actual != degree_signatures(target):
        raise ValueError(f"The table does not match the finite degree signatures at target {target}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--census", action="store_true", help="emit the reference row census")
    parser.add_argument("--target", type=int, choices=(58, 72, 73), default=58)
    parser.add_argument("--paired", action="store_true", help="emit the fully paired 72-line chart census")
    args = parser.parse_args()
    if args.paired and (args.target != 72 or not args.census):
        parser.error("The paired chart requires --target 72 --census")
    if args.target == 73 and not args.census:
        parser.error("The 73-line chart has fixed degree signatures. Use --census for its row counts.")
    table = writer(sys.stdout, lineterminator="\n")
    if args.census:
        table.writerow(("support", "symmetries", "row_orders", "checked"))
        width = 9 if args.target == 58 else 10
        regular = width if args.paired else width - 1
        for cycles in supports(regular):
            counts = Counter(cycles)
            symmetries = prod((2 * k)**n * factorial(n) for k, n in counts.items()) // 2**counts[2]
            if args.paired:
                # Only fixed-point-free involutions can undo a reversed order.
                group = row_group(cycles)
                if len(group) != symmetries:
                    raise ValueError("Unexpected row symmetry group size")
                involutions = sum(all(p[i] != i and p[p[i]] == i for i in range(width)) for p in group)
                half_width = width // 2
                rows = (factorial(width) + involutions * 2**half_width * factorial(half_width)) // (2 * symmetries)
            elif width == 10:
                # A relabeling fixes the singleton and cannot undo its reversal.
                rows = factorial(width) // (2 * symmetries)
            else:
                rows = sum(1 for _ in row_orbits(cycles, singleton=True))
            table.writerow(("+".join(map(str, cycles)), symmetries, rows, rows * factorial(width) // 2))
    else:
        table.writerows(degree_signatures(args.target))
