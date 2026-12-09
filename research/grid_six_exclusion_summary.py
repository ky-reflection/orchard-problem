"""Combine grid exclusions without counting a class twice."""

import argparse
from collections import Counter, defaultdict
from csv import DictReader, DictWriter
import hashlib
from itertools import chain, combinations
import json
from pathlib import Path

from grid_direction_symmetry import read_matching
from grid_joint_saturation import separated_axes
from grid_orbit_search import representatives
from grid_real import cells_for


def read_jsonl(paths):
    for path in paths:
        with path.open() as stream:
            yield from map(json.loads, stream)


def sweep_rows(paths, orbits, universe):
    if not paths:
        return
    from grid_six_wiring_sweep import check_finished

    digest = hashlib.sha256(orbits.read_bytes()).hexdigest()
    for path in paths:
        manifest = json.loads((path / "run.json").read_text())
        indexes = manifest["indexes"]
        if manifest["orbits_sha256"] != digest or indexes != sorted(set(indexes)) or not set(indexes) <= universe.keys():
            raise ValueError(f"The manifest in {path} does not match the orbit table")
        size = manifest["batch_size"]
        if size < 1:
            raise ValueError(f"Invalid batch size in {path}")
        for batch in sorted(path.glob("batch-*")):
            start = int(batch.name.removeprefix("batch-")) * size
            if not 0 <= start < len(indexes):
                raise ValueError(f"Batch {batch} is outside the manifest")
            yield from check_finished(batch, set(indexes[start:start + size]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbits", type=Path)
    parser.add_argument("--whole", type=Path, action="append", default=[])
    parser.add_argument("--anchored", type=Path, action="append", default=[])
    parser.add_argument("--algebra", type=Path, action="append", default=[])
    parser.add_argument("--wiring-sweep", type=Path, action="append", default=[])
    parser.add_argument("--target", type=int, choices=(41, 42), default=42)
    parser.add_argument("--require-complete", action="store_true")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.target == 41 and (args.anchored or args.algebra):
        parser.error("The anchored and algebra CSV options apply to the 42-line census")
    if args.wiring_sweep and args.target != 41:
        parser.error("--wiring-sweep requires the 41-line census")
    with args.orbits.open() as stream:
        universe = {i: row for i, row in enumerate(DictReader(stream))
                    if row.get(f"eligible_{args.target}", "1") == "1"}
    excluded = {}
    for path in args.algebra:
        with path.open() as stream:
            for row in DictReader(stream):
                if row["excludes_42"] == "1":
                    excluded[int(row["orbit"])] = "algebra"
    for row in chain(read_jsonl(args.whole), sweep_rows(args.wiring_sweep, args.orbits, universe)):
        if row["pivot"] is not None or row.get("target", 42) != args.target:
            raise ValueError(f"Expected a whole-orbit result at {args.target} lines")
        if "canonical_support" in row:
            raise ValueError("Chart restrictions require a separate global coverage audit")
        if row["status"] == "unsat":
            if row.get("verified_cuts", 0):
                proof = "algebra_cuts"
            elif row.get("mode") == "axis_order_census":
                if args.target != 41 or not 0 <= row["retained_orders"] <= row["checked_orders"] or not row["checked_orders"]:
                    raise ValueError("Invalid retained-axis census")
                proof = "axis_order_census"
            elif row.get("mode") == "wiring":
                if "verified_orders" not in row:
                    raise ValueError("Replay wiring exclusions before adding them to the coverage ledger")
                proof = "wiring"
            elif row.get("mode") == "reflection_sector":
                if (args.target != 41 or not row.get("exhaustive") or
                        row.get("verified_orders") != len(row["chambers"]) or
                        row.get("verified_patterns") != sum(len(c["patterns"]) for c in row["chambers"]) or
                        any(p["reason"] is None for c in row["chambers"] for p in c["patterns"])):
                    raise ValueError("Replay all reflected crossing orders before adding the exclusion")
                proof = "reflection_sector"
            elif row.get("remaining_pivot_matchings"):
                proof = "pivot_certificates"
            elif row.get("incidence_symmetry"):
                proof = "incidence_symmetry"
            elif row.get("mode") == "complete" or "verified_cuts" in row:
                proof = "complete_order"
            else:
                proof = "partial_order"
            excluded.setdefault(row["orbit"], proof)
    certificates = defaultdict(dict)
    for row in read_jsonl(args.anchored):
        if row.get("target", 42) != 42:
            raise ValueError("Expected an anchored result at 42 lines")
        if row["status"] == "unsat":
            certificates[row["orbit"]][row["pivot"]] = tuple(sorted(row["points"]))
    for orbit, proof in certificates.items():
        cycles, mates = read_matching(universe[orbit])
        pivots = dict(representatives(cycles, mates))
        if any(pivots[pivot] != points or mates[pivot] < 0 for pivot, points in proof.items()):
            raise ValueError("A pivot certificate does not match the grid symmetry")
        known = set().union(*proof.values())
        available = {p for p, mate in enumerate(mates) if mate >= 0} - known
        cells = cells_for(cycles)
        if not any(separated_axes(cells, group) for group in combinations(available, 5)):
            excluded.setdefault(orbit, "anchored_order")
    if not excluded.keys() <= universe.keys():
        raise ValueError("An exclusion names an ineligible class")
    if args.require_complete and excluded.keys() != universe.keys():
        raise ValueError(f"{len(universe) - len(excluded)} eligible classes still lack an exclusion")
    with args.output.open("w") as stream:
        writer = DictWriter(stream, fieldnames=["orbit", "cycles", "orbit_size", "proof"], lineterminator="\n")
        writer.writeheader()
        for orbit, proof in sorted(excluded.items()):
            row = universe[orbit]
            writer.writerow({"orbit": orbit, "cycles": row["cycles"], "orbit_size": row["orbit_size"], "proof": proof})
    print(len(excluded), "excluded", len(universe) - len(excluded), "remaining", dict(Counter(excluded.values())))


if __name__ == "__main__":
    main()
