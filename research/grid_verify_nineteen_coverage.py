"""Verify the order coverage of the 19-point upper bound and its exact lower bound."""

from csv import DictReader
from math import factorial
from pathlib import Path
import re

from classical_extensions import bgs_nineteen, data_for
from grid_direction_symmetry import supports
from grid_six_direct_census import row_orders
from grid_verify_order_rechecks import check_counts, read_summary, verify


def read_table(path, coverage):
    ledger = {}
    with path.open() as stream:
        for row in DictReader(stream):
            skipped = int(row.get("skipped", 0))
            key = (skipped, row["support"])
            if key in ledger:
                raise ValueError(f"Duplicate branch summary for {key}")
            expected_rows = coverage[key[1]]
            check_counts(row, path)
            if (int(row["row_orders"]) != expected_rows or
                    int(row["checked"]) != expected_rows * factorial(8) // 2 or
                    int(row["unknown"]) or int(row["possible"])):
                raise ValueError(f"Incomplete proof coverage for {key}")
            if skipped and (int(row["finite_ordinary"]) != 12 - skipped or
                            int(row["degree_cap"]) != (4 if skipped == 4 else 2)):
                raise ValueError(f"Inconsistent ordinary-line restrictions for {key}")
            ledger[key] = row
    return ledger


def main():
    root = Path(__file__).resolve().parent / "results"
    coverage = {"+".join(map(str, cycles)): sum(1 for _ in row_orders(cycles)) for cycles in supports(8)}
    total = sum(coverage.values()) * factorial(8) // 2
    fifty_four = read_table(root / "grid-19-eight-bundled-pairs.csv", coverage)
    full = read_table(root / "grid-19-53-full-bundle-degree-two-exclusions.csv", coverage)
    short = read_table(root / "grid-19-53-short-bundle-exclusions.csv", coverage)
    full_keys = {(0, support) for support in coverage}
    short_keys = {(skipped, support) for skipped in (2, 4) for support in coverage}
    if fifty_four.keys() != full_keys or full.keys() != full_keys or short.keys() != short_keys:
        raise ValueError("The coverage tables must exhaust every grid support in every branch")
    fifty_three = full | short

    recheck_root = root / "grid-19-53-short-bundle-recheck"
    checked_artifacts = 0
    for pilot in sorted(recheck_root.glob("*-pilot.csv")):
        support, skipped = re.fullmatch(r"bundle19-53-(.+)-skipped([24])-pilot", pilot.stem).groups()
        prefix = pilot.stem.removesuffix("-pilot")
        merged = recheck_root / f"{prefix}-rechecks.csv"
        if merged.is_file():
            with merged.open() as stream:
                parts = [(int(row["row_index"]), row) for row in DictReader(stream)]
        else:
            parts = [(int(path.stem.rsplit("range", 1)[1].removesuffix("-high")), read_summary(path))
                     for path in recheck_root.glob(f"{prefix}-range*-high.csv")]
        rechecks = dict(parts)
        if len(rechecks) != len(parts):
            raise ValueError(f"Duplicate recheck summary for {prefix}")
        audited = verify(pilot, recheck_root / f"{prefix}-candidates.csv", rechecks)
        ledger = fifty_three[int(skipped), support]
        if any(ledger[key] != value for key, value in audited.items()):
            raise ValueError(f"The rechecks do not reproduce the coverage ledger for {prefix}")
        checked_artifacts += 1

    _, points = bgs_nineteen()
    determined, _, triples = data_for(points)
    if len(set(points)) != 19 or len(triples) != 52 or max(map(len, determined.values())) != 3:
        raise ValueError("The exact 52-line construction did not reproduce")
    print(f"54 lines: {len(coverage)} supports, {total:,} order pairs excluded")
    print(f"53 lines: {len(fifty_three)} support-branch entries, {3 * total:,} order checks covered")
    print(f"Replayed coverage checks for {checked_artifacts} archived pilots")
    print("Exact construction: 19 distinct points and 52 three-point lines")


if __name__ == "__main__":
    main()
