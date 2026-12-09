"""Search and verify consecutive batches of the six-diagonal census."""

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from csv import DictReader
import gzip
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from grid_direction_symmetry import read_matching
from grid_six_wiring import search, verify


def examine(index, cycles, mates, checker, samples, timeout, nodes, replay_timeout, alternate):
    proof = search(index, cycles, mates, checker, samples, timeout, nodes, alternate, True, True)
    initial = proof["status"]
    if initial == "unsat":
        checked = verify(proof, cycles, mates, checker, replay_timeout, nodes, alternate=not alternate)
    else:
        checked = dict(orbit=index, pivot=None, target=41, mode="wiring", status=initial,
                       orders=proof["orders"], bounds=proof["bounds"])
    checked.update(search_status=initial, search_seconds=proof["seconds"],
                   orders_excluded=len(proof["order_exclusions"]) + len(proof["joint_exclusions"]))
    return checked, proof if initial == "unsat" else None


def write_run(output, config):
    output.mkdir(parents=True, exist_ok=True)
    path = output / "run.json"
    if path.exists():
        if json.loads(path.read_text()) != config:
            raise ValueError("The selection, checker or search settings differ from this run")
        return
    path.write_text(json.dumps(config, sort_keys=True, indent=2) + "\n")


def check_finished(batch, expected):
    with (batch / "checks.jsonl").open() as stream:
        rows = list(map(json.loads, stream))
    indexes = {r["orbit"] for r in rows}
    if indexes != expected or len(rows) != len(expected):
        raise ValueError(f"Completed batch {batch.name} does not cover its assigned classes")
    if any(r["target"] != 41 or r["mode"] != "wiring" or
           (r["status"] == "unsat" and (
               r["search_status"] != "unsat" or r.get("verified_orders") != r["orders_excluded"]
           )) for r in rows):
        raise ValueError(f"Completed batch {batch.name} has invalid replay records")
    proof_indexes = set()
    with gzip.open(batch / "proofs.jsonl.gz", "rt") as stream:
        for row in map(json.loads, stream):
            index = row["orbit"]
            if index in proof_indexes or row["target"] != 41 or row["mode"] != "wiring" or row["status"] != "unsat":
                raise ValueError(f"Completed batch {batch.name} has invalid proof records")
            proof_indexes.add(index)
    if proof_indexes != {r["orbit"] for r in rows if r["search_status"] == "unsat"}:
        raise ValueError(f"Completed batch {batch.name} has missing proof records")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbits", type=Path)
    parser.add_argument("--wiring", type=Path, required=True)
    parser.add_argument("--selection-file", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--samples", type=int, default=450)
    parser.add_argument("--timeout", type=int, default=4000)
    parser.add_argument("--nodes", type=int, default=200000)
    parser.add_argument("--replay-timeout", type=int, default=30000)
    parser.add_argument("--jobs", type=int, default=10)
    parser.add_argument("--batch-size", type=int, default=160)
    parser.add_argument("--max-batches", type=int)
    parser.add_argument("--alternate-normalization", action="store_true")
    args = parser.parse_args()
    selected = set(map(int, args.selection_file.read_text().split()))
    if not selected or args.batch_size < 1:
        parser.error("Select at least one class and use a positive batch size")
    with args.orbits.open() as stream:
        cases = [(i, *read_matching(row)) for i, row in enumerate(DictReader(stream)) if i in selected]
    if len(cases) != len(selected) or any(mates.count(-1) != 2 for _, _, mates in cases):
        parser.error("Select indices from the six-diagonal table")
    checker = args.wiring.resolve()
    config = dict(orbits_sha256=hashlib.sha256(args.orbits.read_bytes()).hexdigest(),
                  checker_sha256=hashlib.sha256(checker.read_bytes()).hexdigest(),
                  indexes=sorted(selected), samples=args.samples, timeout=args.timeout, nodes=args.nodes,
                  replay_timeout=args.replay_timeout, batch_size=args.batch_size,
                  alternate_normalization=args.alternate_normalization)
    output = args.output.resolve()
    write_run(output, config)
    finished = 0
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for start in range(0, len(cases), args.batch_size):
            group = cases[start:start + args.batch_size]
            batch = output / f"batch-{start // args.batch_size:04d}"
            expected = {i for i, _, _ in group}
            if batch.exists():
                check_finished(batch, expected)
                continue
            with TemporaryDirectory(prefix=f".{batch.name}-", dir=output) as temporary:
                staging = Path(temporary)
                futures = [
                    pool.submit(examine, *case, checker, args.samples, args.timeout, args.nodes,
                                args.replay_timeout, args.alternate_normalization)
                    for case in group
                ]
                with (staging / "checks.jsonl").open("w") as checks, gzip.open(
                    staging / "proofs.jsonl.gz", "wt"
                ) as proofs:
                    for future in as_completed(futures):
                        checked, proof = future.result()
                        if proof is not None:
                            proofs.write(json.dumps(proof, sort_keys=True) + "\n")
                            proofs.flush()
                        checks.write(json.dumps(checked, sort_keys=True) + "\n")
                        checks.flush()
                rows = check_finished(staging, expected)
                staging.rename(batch)
            excluded = sum(row["status"] == "unsat" for row in rows)
            print(json.dumps(dict(batch=batch.name, checked=len(rows), excluded=excluded,
                                  unresolved=len(rows) - excluded)), flush=True)
            finished += 1
            if args.max_batches is not None and finished >= args.max_batches:
                break


if __name__ == "__main__":
    main()
