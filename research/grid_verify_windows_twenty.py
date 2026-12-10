"""Verify closed Windows singleton ranges against their census tables and signed ledger."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from grid_verify_twenty_coverage import check_fifty_eight_ranges


BATCH = re.compile(r"(?:(2\+6|8)-)?d([13])-(\d+)-(\d+)")
ROW_COUNTS = {"3+5": 3024, "2+6": 7592, "8": 11400}
MAC_PREFIX = {1: 636, 3: 690}


def check_checkpoint(folder, signed_cases):
    match = BATCH.fullmatch(folder.name)
    if match is None:
        raise ValueError(f"Invalid Windows checkpoint name: {folder.name}")
    support = match[1] or "3+5"
    degree, start, stop = map(int, match.groups()[1:])
    counts = check_fifty_eight_ranges(folder, support, ROW_COUNTS[support], signed_cases, degree,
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


def read_signed_cases(data):
    records = [json.loads(line) for line in data.splitlines()]
    signed_cases = {(r["support"], r["order"], r["degree"], r["slope"]): r for r in records}
    if len(signed_cases) != len(records):
        raise ValueError("The signed ledger contains duplicate entries")
    return signed_cases


def verify_degree_archive(results, degree, *, three_cycle_support=False):
    completion = (results / "grid-20-58-windows-3plus5-completion.json").read_bytes()
    manifest = json.loads(completion)
    ledger = (results / "grid-20-58-same-neighbor-sign.jsonl").read_bytes()
    signed = read_signed_cases(ledger)
    root = results / "grid-20-58-windows-3plus5-closed"
    ranges = []
    for folder in sorted(root.glob(f"d{degree}-*")):
        _, start, stop, _ = check_checkpoint(folder, signed)
        ranges.append((start, stop))
    expected = {"mac_prefix": [0, MAC_PREFIX[degree]], "windows_ranges": [list(span) for span in ranges],
                "excluded_rows": 3024}
    if (manifest.get("support"), manifest.get("target"), manifest.get("complete_degrees", {}).get(str(degree))) != ("3+5", 58, expected):
        raise ValueError(f"The degree {degree} completion manifest does not match its audit ranges")
    check_complete_degree(results, degree, ranges, signed)
    digest = sha256(completion + ledger)
    if three_cycle_support:
        folder = results / "grid-20-58-same-neighbor-ranges" / f"2+3+3-d{degree}"
        continuation = folder / "checkpoint" if degree == 3 else None
        check_fifty_eight_ranges(folder, "2+3+3", 1268, signed, degree, continuation=continuation)
        digest.update((folder / "audit.json").read_bytes())
        if continuation:
            digest.update((continuation / "audit.json").read_bytes())
    return digest.hexdigest()


def verify_degree_three_archive(results):
    return verify_degree_archive(results, 3)


def verify_four_cycle_archive(results, *, two_cycles=False):
    ledger = (results / "grid-20-58-same-neighbor-sign.jsonl").read_bytes()
    signed = read_signed_cases(ledger)
    digest = sha256(ledger)
    root = results / "grid-20-58-same-neighbor-ranges"
    supports = [("4+4", 1443), ("2+2+4", 2862)]
    if two_cycles:
        supports.append(("2+2+2+2", 485))
    for support, rows in supports:
        for degree in (1, 3):
            folder = root / f"{support}-d{degree}"
            check_fifty_eight_ranges(folder, support, rows, signed, degree)
            digest.update((folder / "audit.json").read_bytes())
    return digest.hexdigest()


def main():
    results = Path(__file__).resolve().parent / "results"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, nargs="?",
                        default=results / "grid-20-58-windows-3plus5-closed")
    parser.add_argument("--ledger", type=Path, default=results / "grid-20-58-same-neighbor-sign.jsonl")
    parser.add_argument("--require-complete-degree", type=int, choices=(1, 3), action="append", default=[],
                        help="verify every row of this degree using both the Mac and Windows archives")
    args = parser.parse_args()
    signed_cases = read_signed_cases(args.ledger.read_bytes())
    stop_by_case = {}
    ranges = {1: [], 3: []}
    for folder in sorted(args.directory.iterdir()):
        degree, start, stop, count = check_checkpoint(folder, signed_cases)
        support = BATCH.fullmatch(folder.name)[1] or "3+5"
        case = support, degree
        if start < stop_by_case.get(case, 0):
            raise ValueError(f"Overlapping Windows checkpoint at {folder}")
        stop_by_case[case] = stop
        if support == "3+5":
            ranges[degree].append((start, stop))
        print(f"{support}, degree {degree} [{start}, {stop}): {count:,} order pairs excluded", flush=True)
    for degree in args.require_complete_degree:
        check_complete_degree(results, degree, ranges[degree], signed_cases)
        print(f"Degree {degree}: all 3,024 rows excluded", flush=True)


if __name__ == "__main__":
    main()
