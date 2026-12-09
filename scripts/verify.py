"""Check the release archives and optionally replay selected computations."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from csv import DictReader
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
RESEARCH = ROOT / "research"
RESULTS = RESEARCH / "results"
SIX_DIAGONAL_41_LOGS = (
    "complete-order-initial",
    "refinements-pilot",
    "focused-replay",
    "stratified-order",
    "algebraic-cuts-verified",
    "degree-replay",
    "degree-algebra-verified",
    "wiring-pilot-replay",
    "wiring-stratified-first-replay",
    "wiring-next-replay",
    "wiring-legacy-replay",
    "wiring-pattern-target-replay",
    "wiring-small-final-replay",
    "wiring-incidence-replay",
    "wiring-turn5-replay",
    "wiring-next-tail-replay",
    "wiring-turn6-tail-replay",
    "wiring-turn7-replay",
    "wiring-turn7-extra-replay",
    "wiring-turn8-replay",
    "wiring-cap4-tail-replay",
    "axis-census",
    "41-fixed-3+4-tail-replay",
    "41-fixed-7-tail-replay",
    "41-fixed-2+5-tail-replay",
    "reflection-replay",
)


def run_python(script, *args, capture=False):
    return subprocess.run(
        [sys.executable, script, *map(str, args)],
        cwd=RESEARCH,
        text=True,
        stdout=subprocess.PIPE if capture else None,
        check=True,
    ).stdout


def read_csv(name):
    with (RESULTS / name).open() as stream:
        return list(DictReader(stream))


def verify_17_coverage(output):
    seven = read_csv("grid-orders-seven-orbits.csv")
    archived = read_csv("grid-orbit42-saturated-summary.csv")
    eligible = {i for i, row in enumerate(seven) if row["eligible_42"] == "1"}
    excluded = {int(row["orbit"]) for row in archived if row["excludes_42"] == "1"}
    if len(seven) != 508 or len(eligible) != 137 or len(archived) != 137 or excluded != eligible:
        raise RuntimeError("Incomplete seven-diagonal coverage at 42 lines")
    print("17 points, 42 lines: 137 eligible seven-diagonal classes have archived exclusions", flush=True)

    six_table = "results/grid-orbit42-six-orbits.csv"
    script = "grid_six_exclusion_summary.py"
    run_python(script, six_table,
               "--whole", "results/grid-orbit42-six-partial-order-snapshot.jsonl",
               "--whole", "results/grid-orbit42-six-complete-order.jsonl",
               "--whole", "results/grid-orbit42-six-algebraic-cuts-verified.jsonl",
               "--anchored", "results/grid-orbit42-six-partial-order-anchored.jsonl",
               "--algebra", "results/grid-orbit42-six-pilot-summary.csv",
               "--require-complete", "--output", output / "six-42.csv")
    run_python(script, "results/grid-orders-seven-orbits.csv", "--target", 41,
               "--whole", "results/grid-orbit41-seven-complete-order-initial.jsonl",
               "--whole", "results/grid-orbit41-seven-order-refinements.jsonl",
               "--whole", "results/grid-orbit41-seven-projective-exclusions.jsonl",
               "--require-complete", "--output", output / "seven-41.csv")
    logs = [arg for name in SIX_DIAGONAL_41_LOGS for arg in ("--whole", f"results/grid-orbit41-six-{name}.jsonl")]
    run_python(script, six_table, "--target", 41, *logs,
               "--wiring-sweep", "results/grid-orbit41-six-wiring-sweep",
               "--require-complete", "--output", output / "six-41.csv")


def verify_20_identity():
    output = run_python("grid_twenty_patterns.py", "2+7",
                        "results/grid-20-59-2+7-algebra-candidate.csv",
                        "--identity", "results/grid-20-59-2+7-identity.json", capture=True)
    record = json.loads(output)
    if record["order"] != 898034777 or record["status"] != "excluded" or not any(
        item.get("algebra", {}).get("identity") for item in record["patterns"]
    ):
        raise RuntimeError("The polynomial identity for the 59-line case did not replay")
    print("20 points, 59 lines: polynomial identity and crossing-list exclusion verified", flush=True)


def replay_18(output, jobs):
    binary = output / "orchard-perfect"
    compiler = shlex.split(os.environ.get("CXX", "clang++"))
    subprocess.run([*compiler, "-O3", "-DNDEBUG", "-std=c++20", "grid_perfect_ordinary.cpp", "-o", str(binary)],
                   cwd=RESEARCH, check=True)
    cases = (
        (48, 0, read_csv("grid-even18-perfect-ordinary.csv")),
        (47, 3, read_csv("grid-even18-three-extra-ordinary.csv")),
    )

    def replay(task):
        line_count, excess, expected = task
        support = expected["support"]
        command = [str(binary), support, "300000", str(excess)]
        report = subprocess.check_output(command, cwd=RESEARCH, text=True)
        actual, = DictReader(report.splitlines())
        fields = ("support", "symmetries", "row_orders", "checked")
        exclusions = int(actual["matching_excluded"]) + int(actual["wiring_excluded"])
        if (any(actual[field] != expected[field] for field in fields)
                or exclusions != int(actual["checked"]) or int(actual["unknown"]) or int(actual["possible"])):
            raise RuntimeError(f"Incomplete {line_count}-line replay for support {support}")
        return int(actual["checked"])

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for line_count, excess, expected in cases:
            count = sum(pool.map(replay, ((line_count, excess, row) for row in expected)))
            if len(expected) != 7 or len({row["support"] for row in expected}) != 7 or count != 65_842_560:
                raise RuntimeError(f"Unexpected {line_count}-line coverage at 18 points")
            print(f"18 points, {line_count} lines: replayed all {count:,} order pairs", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay-18", action="store_true", help="rebuild and run both 18-point enumerations")
    parser.add_argument("--replay-17-final", action="store_true", help="replay the final 17-point exclusion")
    parser.add_argument("--drat-trim", type=Path, help="check the archived DRAT certificates with this executable")
    parser.add_argument("--jobs", type=int, default=2, help="workers for the optional 18-point and DRAT replays")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.drat_trim is not None and not (args.drat_trim.is_file() and os.access(args.drat_trim, os.X_OK)):
        parser.error("--drat-trim must point to an executable file")

    with TemporaryDirectory(prefix="orchard-release-verify-") as temporary:
        output = Path(temporary)
        verify_17_coverage(output)
        run_python("grid_verify_nineteen_coverage.py")
        run_python("grid_verify_twenty_coverage.py")
        verify_20_identity()
        if args.replay_18:
            replay_18(output, args.jobs)
        if args.replay_17_final:
            run_python("grid_six_reflection.py", "results/grid-orbit42-six-orbits.csv", "--orbit", 12970,
                       "--ranks", "results/grid-orbit41-six-axis-retained-ranks.jsonl",
                       "--replay", "results/grid-orbit41-six-reflection-proof.jsonl", "--exhaustive",
                       "--output", output / "reflection-replay.jsonl")
        if args.drat_trim:
            for ledger in ("grid-20-58-same-neighbor-sign.jsonl", "grid-21-65-sign.jsonl"):
                run_python("grid_verify_same_neighbor_sign.py", RESULTS / ledger,
                           "--drat-trim", args.drat_trim.resolve(), "--jobs", args.jobs)


if __name__ == "__main__":
    main()
