"""Combine the exhaustive two-sector order census with six-diagonal checks."""

import argparse
from collections import Counter, defaultdict
from csv import DictReader
from itertools import permutations
import json
from pathlib import Path
import subprocess

from grid_direction_symmetry import cells_for, color_preserving_generators, read_matching, relabel
from grid_six_orbits import axis_exchange


SUPPORTS = ((2, 2, 3), (3, 4), (2, 5), (7,))


def row_group(cycles, singleton=False):
    cells = cells_for(cycles)
    regular = sum(cycles)
    width = regular + singleton
    generators = []
    for image in color_preserving_generators(cycles):
        rows = {cells[i][0]: cells[j][0] for i, j in enumerate(image)}
        generators.append(tuple(rows.get(i, i) for i in range(width)))
    identity = tuple(range(width))
    group = [identity]
    known = {identity}
    for image in group:
        for generator in generators:
            product = tuple(generator[i] for i in image)
            if product not in known:
                known.add(product)
                group.append(product)
    return group


def row_orbits(cycles, singleton=False):
    width = sum(cycles) + singleton
    group = row_group(cycles, singleton)
    covered = set()
    for candidate in permutations(range(width)):
        if candidate[0] > candidate[-1] or candidate in covered:
            continue
        orbit = set()
        for image in group:
            transformed = tuple(image[i] for i in candidate)
            orbit.add(min(transformed, transformed[::-1]))
        covered.update(orbit)
        yield candidate, orbit


def row_orders(cycles):
    return (representative for representative, _ in row_orbits(cycles))


def rank_permutations(cycles, rows, columns, singleton=False):
    cells = cells_for(cycles)
    if singleton:
        index = sum(cycles)
        cells = (*cells, (index, index))
    x = {cell: i for i, cell in enumerate(rows)}
    y = {cell: i for i, cell in enumerate(columns)}
    for sign in (1, -1):
        start = sorted(cells, key=lambda cell: (x[cell[0]], sign * y[cell[1]]))
        end = sorted(cells, key=lambda cell: (sign * y[cell[1]], x[cell[0]]))
        labels = {cell: i for i, cell in enumerate(end)}
        yield tuple(labels[cell] for cell in start)


def validate_orders(cycles, prefix):
    name = "+".join(map(str, cycles))
    summary_path = prefix.with_name(f"{prefix.name}-{name}.csv")
    candidates_path = prefix.with_name(f"{prefix.name}-{name}-candidates.csv")
    with summary_path.open() as stream:
        summary, = list(DictReader(stream))
    rows = {order: i for i, order in enumerate(row_orders(cycles))}
    columns = {order: i for i, order in enumerate(
        order for order in permutations(range(7)) if order[0] < order[-1]
    )}
    checked = len(rows) * len(columns)
    if summary["support"] != name or int(summary["row_orders"]) != len(rows) or int(summary["checked"]) != checked:
        raise ValueError(f"Incomplete order census for support {name}")
    if sum(int(summary[k]) for k in ("matching_excluded", "wiring_excluded", "unknown", "possible")) != checked:
        raise ValueError(f"Invalid verdict counts for support {name}")
    seen = set()
    statuses = Counter()
    with candidates_path.open() as stream:
        for row in DictReader(stream):
            rank = int(row["order"])
            x_order, y_order = (tuple(map(int, row[axis].split())) for axis in ("rows", "columns"))
            if rows[x_order] * len(columns) + columns[y_order] != rank or rank in seen:
                raise ValueError(f"Invalid or duplicate order {rank} for support {name}")
            seen.add(rank)
            statuses[row["status"]] += 1
            actual = tuple(tuple(map(int, row[k].split())) for k in ("first_sector", "second_sector"))
            if actual != tuple(rank_permutations(cycles, x_order, y_order)):
                raise ValueError(f"Incorrect sector permutations for order {rank} in support {name}")
    expected = {"budget": int(summary["unknown"]), "possible": int(summary["possible"])}
    if statuses != Counter(expected):
        raise ValueError(f"The candidate table is missing order pairs for support {name}")
    return candidates_path, checked, len(seen)


def lift_rank_orders(cycles, direct_orders_path, retained_path, survivors):
    cells = cells_for(cycles)
    generators = [(g, False) for g in color_preserving_generators(cycles)] + [(axis_exchange(cycles), True)]
    identity = (tuple(range(14)), False)
    transformations = [identity]
    visited = {identity}
    for image, transposed in transformations:
        for generator, swaps in generators:
            product = (tuple(generator[i] for i in image), transposed ^ swaps)
            if product not in visited:
                visited.add(product)
                transformations.append(product)

    inverse_transforms = []
    for image, transposed in transformations:
        reverse_cell = [0] * 14
        for before, after in enumerate(image):
            reverse_cell[after] = before
        axes = tuple({cells[i][axis]: cells[old][axis ^ transposed]
                      for i, old in enumerate(reverse_cell)} for axis in (0, 1))
        inverse_transforms.append(axes)

    raw_matches = defaultdict(list)
    for orbit, mates in survivors:
        for (image, transposed), axes in zip(transformations, inverse_transforms):
            raw_matches[relabel(mates, image)].append((orbit, transposed, axes))
    with direct_orders_path.open() as stream:
        orders = {row["order"]: tuple(tuple(map(int, row[axis].split())) for axis in ("rows", "columns"))
                  for row in DictReader(stream)}
    point_for_axis = tuple({cell[axis]: i for i, cell in reversed(list(enumerate(cells)))} for axis in (0, 1))
    result = defaultdict(set)
    with retained_path.open() as stream:
        for row in DictReader(stream):
            if row["status"] not in ("possible", "budget") or row["reflected"] not in ("0", "1"):
                raise ValueError("The fixed matching check returned an unexpected status")
            charts = orders[row["order"]]
            if row["reflected"] == "1":
                charts = (charts[0], charts[1][::-1])
            mates = tuple(int(row[f"mate_{i}"]) for i in range(14))
            for orbit, transposed, axes in raw_matches.get(mates, ()):
                ranks = tuple(tuple(point_for_axis[axis ^ transposed][axes[axis][label]]
                                    for label in charts[axis]) for axis in (0, 1))
                if transposed:
                    ranks = ranks[::-1]
                result[orbit].add(ranks)
                result[orbit].add(tuple(order[::-1] for order in ranks))
    if set(result) != {orbit for orbit, _ in survivors}:
        raise ValueError("The retained rank orders do not cover every surviving diagonal orbit")
    return [dict(orbit=orbit, axis_orders=sorted(ranks)) for orbit, ranks in sorted(result.items())]


def exclude_support(cycles, prefix, executable, orbits, nodes, retained_dir):
    path, checked, retained = validate_orders(cycles, prefix)
    name = "+".join(map(str, cycles))
    command = [executable, "--six-order-candidates", name, path]
    if nodes:
        command.append(str(nodes))
    retained_path = retained_dir / f"{name}-wirings.csv" if retained_dir else None
    if retained_path:
        command.append(retained_path)
    run = subprocess.run(command, text=True, capture_output=True, check=True)
    excluded = set()
    for row in DictReader(run.stdout.splitlines()):
        support, mates = read_matching(row)
        if support != cycles or mates.count(-1) != 2 or row["eligible_41"] != "0":
            raise ValueError("The diagonal checker returned a row outside the selected support")
        excluded.add(mates)
    print(run.stderr.strip())
    exclusions = [dict(orbit=orbit, pivot=None, target=41, status="unsat", mode="axis_order_census",
                       cycles=name, checked_orders=checked, retained_orders=retained, wiring_nodes=nodes)
                  for orbit, mates in orbits if mates in excluded]
    rank_orders = []
    if retained_path:
        survivors = [(orbit, mates) for orbit, mates in orbits if mates not in excluded]
        rank_orders = lift_rank_orders(cycles, path, retained_path, survivors)
        print(f"{name}: lifted orders for {len(rank_orders)} orbit representatives",
              f"with {sum(len(row['axis_orders']) for row in rank_orders)} rank pairs")
    return exclusions, rank_orders


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbits", type=Path)
    parser.add_argument("--prefix", required=True, type=Path)
    parser.add_argument("--orders", required=True, type=Path)
    parser.add_argument("--support", action="append")
    parser.add_argument("--nodes", type=int, default=8000)
    parser.add_argument("--retained-dir", type=Path)
    parser.add_argument("--rank-output", type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    if args.nodes < 0:
        parser.error("The wiring state limit must be nonnegative")
    if bool(args.retained_dir) != bool(args.rank_output) or (args.retained_dir and not args.nodes):
        parser.error("Retained ranks require both output paths and a positive state limit")
    if args.retained_dir:
        args.retained_dir.mkdir(parents=True, exist_ok=True)
    orbits = {cycles: [] for cycles in SUPPORTS}
    with args.orbits.open() as stream:
        for i, row in enumerate(DictReader(stream)):
            if row.get("eligible_41", "1") == "1":
                cycles, mates = read_matching(row)
                orbits[cycles].append((i, mates))
    records = []
    ranks = []
    for cycles in SUPPORTS:
        if args.support and "+".join(map(str, cycles)) not in args.support:
            continue
        exclusions, orders = exclude_support(cycles, args.prefix, args.orders.resolve(), orbits[cycles],
                                              args.nodes, args.retained_dir)
        records.extend(exclusions)
        ranks.extend(orders)
    args.output.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in records))
    if args.rank_output:
        args.rank_output.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in ranks))
    print("Excluded orbit representatives by support:", dict(Counter(row["cycles"] for row in records)))


if __name__ == "__main__":
    main()
