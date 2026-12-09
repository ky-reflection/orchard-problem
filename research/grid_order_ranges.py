"""Run disjoint ranges of canonical row orders and verify their coverage."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from csv import DictReader, DictWriter
from math import factorial
from pathlib import Path
import subprocess

from grid_same_neighbor import verify_degree_profiles


COUNTS = ("checked", "matching_excluded", "wiring_excluded", "unknown", "possible")


def run_range(command, directory, start, stop, reference, retain, symmetry, singleton=False):
    summary_path = directory / f"rows-{start:05d}-{stop:05d}.csv"
    candidates_path = summary_path.with_suffix(".candidates.csv")
    if retain:
        command = [*command, "--candidates", str(candidates_path)]
    command = [*command, *(option for option, _ in symmetry)]
    run = subprocess.run([*command, "--row-range", str(start), str(stop)],
                         check=True, capture_output=True, text=True)
    row, = list(DictReader(run.stdout.splitlines()))
    if any(row[key] != reference[key] for key in ("support", "symmetries")):
        raise ValueError("The range belongs to a different support")
    width = sum(map(int, row["support"].split("+"))) + singleton
    columns = factorial(width) // 2
    if int(row["row_orders"]) != stop - start or int(row["checked"]) != (stop - start) * columns:
        raise ValueError("The range count does not match the canonical row orders")
    excluded = sum(int(row[key]) for _, key in symmetry)
    if excluded + sum(int(row[key]) for key in COUNTS[1:]) != int(row["checked"]):
        raise ValueError("The range is missing verdicts")
    if retain:
        with candidates_path.open() as stream:
            reader = DictReader(stream)
            candidate_columns = reader.fieldnames
            candidates = list(reader)
        indexes = [int(candidate["order"]) for candidate in candidates]
        if indexes != sorted(set(indexes)) or any(not start * columns <= i < stop * columns for i in indexes):
            raise ValueError("The candidate order indices must belong to the range")
        if len(candidates) != int(row["unknown"]) + int(row["possible"]):
            raise ValueError("Unexpected rows in the candidate table")
        for status, count in (("budget", "unknown"), ("possible", "possible")):
            if sum(candidate["status"] == status for candidate in candidates) != int(row[count]):
                raise ValueError("The range candidate table does not match the verdict counts")
    else:
        candidate_columns, candidates = None, []
    summary_path.write_text(run.stdout)
    print(row["support"], start, stop, row["unknown"], row["possible"], flush=True)
    return row, candidate_columns, candidates


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("census", type=Path, help="previously verified canonical row census")
    parser.add_argument("support")
    parser.add_argument("directory", type=Path)
    parser.add_argument("--executable", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--chunks", type=int, help="number of row ranges, independent of the worker count")
    parser.add_argument("--row-range", nargs=2, metavar=("BEGIN", "END"), type=int,
                        help="scan only these canonical rows using half-open bounds")
    parser.add_argument("--states", type=int, default=12000)
    parser.add_argument("--axis-exchange", action="store_true")
    parser.add_argument("--column-twins", action="store_true")
    parser.add_argument("--retain", action="store_true", help="record surviving orders")
    branch = parser.add_mutually_exclusive_group(required=True)
    branch.add_argument("--skipped", type=int, choices=(0, 2, 4))
    branch.add_argument("--excess", type=int, choices=range(7))
    branch.add_argument("--four-line-degree", type=int, choices=(0, 2, 4))
    branch.add_argument("--bundle-21", metavar=("TARGET", "DEGREE"), nargs=2, type=int,
                        help="21-point chart with an infinity point of ordinary degree two or four")
    branch.add_argument("--singleton-degree", type=int, choices=(1, 3), help="two axes with one common singleton")
    branch.add_argument("--singleton-72", type=int, choices=(1, 3), help="third infinity degree at 72 lines")
    branch.add_argument("--singleton-22", action="store_true", help="73-line chart with zero ordinary excess")
    branch.add_argument("--four-hub-72", action="store_true", help="paired chart with four ordinary degree-three hubs")
    parser.add_argument("--degree-profiles", type=Path, help="finite degree signatures from grid_same_neighbor.py")
    args = parser.parse_args()
    if args.jobs < 1 or args.states < 1 or (args.chunks is not None and args.chunks < 1):
        parser.error("The job, chunk, and state limits must be positive")
    with args.census.open() as stream:
        reference, = (row for row in DictReader(stream) if row["support"] == args.support)
    total = int(reference["row_orders"])
    begin, end = args.row_range or (0, total)
    if not 0 <= begin < end <= total:
        parser.error(f"The chosen row range must be nonempty and within 0 to {total}")
    length = end - begin
    jobs = min(length, args.jobs)
    chunks = min(length, args.chunks if args.chunks is not None else jobs)
    singleton_degree = args.singleton_degree or args.singleton_72
    if (singleton_degree is not None) != (args.degree_profiles is not None):
        parser.error("The singleton chart requires its third degree and the degree profile table")
    if args.four_hub_72:
        if sum(map(int, args.support.split("+"))) != 10:
            parser.error("The paired 72-line chart needs ten rows in its cycle components")
        mode = ["four-hub-72"]
    elif args.singleton_22:
        if sum(map(int, args.support.split("+"))) != 9:
            parser.error("The 73-line chart needs nine rows in its cycle components")
        mode = ["singleton-22"]
    elif singleton_degree is not None:
        target = 72 if args.singleton_72 else 58
        regular_rows = 9 if target == 72 else 8
        if sum(map(int, args.support.split("+"))) != regular_rows:
            parser.error(f"The singleton chart needs {regular_rows} rows in the cycle components")
        verify_degree_profiles(args.degree_profiles, target)
        mode = ["singleton-72" if target == 72 else "singleton-bundle",
                str(singleton_degree), str(args.degree_profiles.resolve())]
    elif args.bundle_21 is not None:
        target, degree = args.bundle_21
        if target not in (65, 66) or degree not in (2, 4) or sum(map(int, args.support.split("+"))) != 9:
            parser.error("The 21-point search requires target 65 or 66, degree two or four, and a nine-row support")
        ordinary = 210 - 3 * target - degree
        maximum_degree = degree if target == 66 else 4
        mode = ["bundle", str(ordinary), str(degree), str(maximum_degree)]
    elif args.four_line_degree is not None:
        if sum(map(int, args.support.split("+"))) != 8:
            parser.error("The four-point-line case needs an eight-row support")
        mode = [f"four-line-d{args.four_line_degree}"]
    elif args.skipped is None:
        mode = [str(args.excess)]
    else:
        if sum(map(int, args.support.split("+"))) != 8:
            parser.error("The bundled 53-line search needs an eight-row support")
        mode = ["bundle-saturation" if args.skipped == 2 else "bundle",
                str(12 - args.skipped), str(args.skipped), "4" if args.skipped == 4 else "2", "0"]
    command = [str(args.executable.resolve()), args.support, str(args.states), *mode]
    directory = args.directory.resolve()
    directory.mkdir(parents=True)
    singleton = singleton_degree is not None or args.singleton_22
    retain = (args.retain or singleton or args.skipped is not None or args.four_line_degree is not None
              or args.bundle_21 is not None or args.four_hub_72)
    symmetry = []
    if args.axis_exchange:
        symmetry.append(("--axis-exchange", "axis_exchange_excluded"))
    if args.column_twins:
        symmetry.append(("--column-twins", "column_twin_excluded"))
    symmetry_fields = tuple(field for _, field in symmetry)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = [pool.submit(run_range, command, directory, begin + length * i // chunks,
                               begin + length * (i + 1) // chunks, reference, retain, symmetry, singleton)
                   for i in range(chunks)]
        parts = [future.result() for future in results]
    if length != total:
        return
    summary = dict(reference)
    for key in (*COUNTS, *symmetry_fields):
        summary[key] = sum(int(part[0][key]) for part in parts)
    if summary["checked"] != int(reference["checked"]):
        raise ValueError("The ranges do not cover the canonical census")
    with (directory / "summary.csv").open("w") as stream:
        writer = DictWriter(stream, fieldnames=list(summary), lineterminator="\n")
        writer.writeheader()
        writer.writerow(summary)
    if retain:
        with (directory / "candidates.csv").open("w") as stream:
            writer = DictWriter(stream, fieldnames=parts[0][1], lineterminator="\n")
            writer.writeheader()
            for _, _, candidates in parts:
                writer.writerows(candidates)


if __name__ == "__main__":
    main()
