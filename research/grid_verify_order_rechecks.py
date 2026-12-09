"""Verify coverage of a canonical order pilot and its exact row rechecks."""

import argparse
from collections import Counter
from csv import DictReader, DictWriter
from itertools import permutations
from pathlib import Path

from grid_six_direct_census import rank_permutations, row_orders


VERDICTS = ("matching_excluded", "wiring_excluded", "unknown", "possible")
SYMMETRIES = ("axis_exchange_excluded", "column_twin_excluded")


def check_counts(row, path):
    symmetry_total = sum(int(row.get(field) or 0) for field in SYMMETRIES)
    if symmetry_total + sum(int(row[field]) for field in VERDICTS) != int(row["checked"]):
        raise ValueError(f"The verdict counts do not cover {path}")


def read_summary(path):
    with path.open() as stream:
        row, = DictReader(stream)
    check_counts(row, path)
    return row


def verify(pilot, retained, rechecks):
    summary = read_summary(pilot)
    cycles = tuple(map(int, summary["support"].split("+")))
    width = sum(cycles)
    rows = {order: i for i, order in enumerate(row_orders(cycles))}
    columns = {order: i for i, order in enumerate(
        order for order in permutations(range(width)) if order[0] < order[-1]
    )}
    if int(summary["row_orders"]) != len(rows) or int(summary["checked"]) != len(rows) * len(columns):
        raise ValueError("The pilot must cover the whole canonical order census")

    statuses = Counter()
    seen = set()
    with retained.open() as stream:
        for record in DictReader(stream):
            order = int(record["order"])
            x, y = (tuple(map(int, record[axis].split())) for axis in ("rows", "columns"))
            rank = rows[x] * len(columns) + columns[y]
            if order != rank or rank in seen:
                raise ValueError(f"Incorrect or duplicate candidate order {order}")
            sectors = tuple(tuple(map(int, record[key].split())) for key in ("first_sector", "second_sector"))
            if sectors != tuple(rank_permutations(cycles, x, y)):
                raise ValueError(f"Wrong sector permutations for order {order}")
            seen.add(rank)
            statuses[record["status"]] += 1
    expected = Counter(budget=int(summary["unknown"]), possible=int(summary["possible"]))
    if statuses != expected:
        raise ValueError("Candidate statuses do not match the pilot summary")

    required = {order // len(columns) for order in seen}
    if rechecks.keys() != required:
        raise ValueError(f"Expected exact rechecks of rows {sorted(required)}")
    for index, row in rechecks.items():
        check_counts(row, f"recheck of row {index}")
        if (row["support"] != summary["support"] or row["symmetries"] != summary["symmetries"] or
                int(row["row_orders"]) != 1 or int(row["checked"]) != len(columns) or
                int(row["unknown"]) or int(row["possible"]) or
                any(int(row.get(field) or 0) for field in SYMMETRIES)):
            raise ValueError(f"The recheck must exclude the complete row {index}")

    summary.update(wiring_excluded=str(int(summary["wiring_excluded"]) + len(seen)), unknown="0", possible="0")
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pilot", type=Path)
    parser.add_argument("candidates", type=Path)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--row", metavar=("INDEX", "SUMMARY"), nargs=2, action="append", default=[])
    source.add_argument("--rechecks", type=Path, help="merged one-row summaries with a row_index column")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.rechecks:
        with args.rechecks.open() as stream:
            records = [(int(row["row_index"]), row) for row in DictReader(stream)]
    else:
        paths = [Path(path).resolve() for _, path in args.row]
        if len(set(paths)) != len(paths):
            parser.error("Every row must have its own recheck summary")
        records = [(int(i), read_summary(path)) for (i, _), path in zip(args.row, paths)]
    rechecks = dict(records)
    if len(rechecks) != len(records):
        parser.error("Every row must have its own recheck summary")
    summary = verify(args.pilot, args.candidates, rechecks)
    with args.output.open("w") as stream:
        writer = DictWriter(stream, fieldnames=list(summary), lineterminator="\n")
        writer.writeheader()
        writer.writerow(summary)


if __name__ == "__main__":
    main()
