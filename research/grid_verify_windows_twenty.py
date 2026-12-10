"""Verify closed Windows 3+5 ranges against their census tables and signed ledger."""

import argparse
import json
from pathlib import Path
import re

from grid_verify_twenty_coverage import check_fifty_eight_ranges


BATCH = re.compile(r"d([13])-(\d+)-(\d+)")


def check_checkpoint(folder, signed_cases):
    match = BATCH.fullmatch(folder.name)
    if match is None:
        raise ValueError(f"Invalid Windows checkpoint name: {folder.name}")
    degree, start, stop = map(int, match.groups())
    counts = check_fifty_eight_ranges(folder, "3+5", 3024, signed_cases, degree,
                                    start_row=start, covered_rows=stop)
    return degree, start, stop, counts["checked"]


def main():
    results = Path(__file__).resolve().parent / "results"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, nargs="?",
                        default=results / "grid-20-58-windows-3plus5-closed")
    parser.add_argument("--ledger", type=Path, default=results / "grid-20-58-same-neighbor-sign.jsonl")
    args = parser.parse_args()
    records = [json.loads(line) for line in args.ledger.read_text(encoding="utf-8").splitlines()]
    signed_cases = {(r["support"], r["order"], r["degree"], r["slope"]): r for r in records}
    if len(signed_cases) != len(records):
        raise ValueError("The signed ledger contains duplicate entries")
    stop_by_degree = {}
    for folder in sorted(args.directory.iterdir()):
        degree, start, stop, count = check_checkpoint(folder, signed_cases)
        if start < stop_by_degree.get(degree, 0):
            raise ValueError(f"Overlapping Windows checkpoint at {folder}")
        stop_by_degree[degree] = stop
        print(f"Degree {degree} [{start}, {stop}): {count:,} order pairs excluded", flush=True)


if __name__ == "__main__":
    main()
