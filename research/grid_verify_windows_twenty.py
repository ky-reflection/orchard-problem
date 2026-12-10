"""Verify closed Windows 3+5 ranges against their census tables and signed ledger."""

import argparse
import json
from pathlib import Path
import re

from grid_verify_twenty_coverage import check_fifty_eight_ranges


BATCH = re.compile(r"d([13])-(\d+)-(\d+)")
MAC_PREFIX = {1: 636, 3: 690}


def check_checkpoint(folder, signed_cases):
    match = BATCH.fullmatch(folder.name)
    if match is None:
        raise ValueError(f"Invalid Windows checkpoint name: {folder.name}")
    degree, start, stop = map(int, match.groups())
    counts = check_fifty_eight_ranges(folder, "3+5", 3024, signed_cases, degree,
                                    start_row=start, covered_rows=stop)
    return degree, start, stop, counts["checked"]


def first_continuation_gap(degree, ranges):
    cursor = MAC_PREFIX[degree]
    for start, stop in ranges:
        if start < cursor:
            raise ValueError(f"Degree {degree} has overlapping coverage at row {start}")
        if start > cursor:
            return cursor, start
        cursor = stop
    return (cursor, 3024) if cursor != 3024 else None


def check_complete_degree(results, degree, ranges, signed_cases):
    if gap := first_continuation_gap(degree, ranges):
        raise ValueError(f"Degree {degree} is missing rows [{gap[0]}, {gap[1]})")
    prefix = results / "grid-20-58-same-neighbor-ranges" / f"3+5-d{degree}"
    check_fifty_eight_ranges(prefix, "3+5", 3024, signed_cases, degree, covered_rows=MAC_PREFIX[degree])


def main():
    results = Path(__file__).resolve().parent / "results"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, nargs="?",
                        default=results / "grid-20-58-windows-3plus5-closed")
    parser.add_argument("--ledger", type=Path, default=results / "grid-20-58-same-neighbor-sign.jsonl")
    parser.add_argument("--require-complete-degree", type=int, choices=(1, 3), action="append", default=[],
                        help="verify every row of this degree using both the Mac and Windows archives")
    args = parser.parse_args()
    records = [json.loads(line) for line in args.ledger.read_text(encoding="utf-8").splitlines()]
    signed_cases = {(r["support"], r["order"], r["degree"], r["slope"]): r for r in records}
    if len(signed_cases) != len(records):
        raise ValueError("The signed ledger contains duplicate entries")
    stop_by_degree = {}
    ranges = {1: [], 3: []}
    for folder in sorted(args.directory.iterdir()):
        degree, start, stop, count = check_checkpoint(folder, signed_cases)
        if start < stop_by_degree.get(degree, 0):
            raise ValueError(f"Overlapping Windows checkpoint at {folder}")
        stop_by_degree[degree] = stop
        ranges[degree].append((start, stop))
        print(f"Degree {degree} [{start}, {stop}): {count:,} order pairs excluded", flush=True)
    for degree in args.require_complete_degree:
        check_complete_degree(results, degree, ranges[degree], signed_cases)
        print(f"Degree {degree}: all 3,024 rows excluded", flush=True)


if __name__ == "__main__":
    main()
