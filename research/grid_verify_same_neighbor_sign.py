"""Rebuild the signed incidence formula and check its archived DRAT refutation."""

import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import gzip
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from grid_same_neighbor_sign import build
from leave_incidence_sat import implications, model_table


def desargues_clauses(triples, variables):
    vertices = max(max(t) for t in variables) + 1
    used = {pair for triple in triples for pair in combinations(triple, 2)}
    edges = set(combinations(range(vertices), 2)) - used
    third = model_table(triples, variables,
                        dict(vertices=vertices, edges=edges, infinity_triple=tuple(range(vertices - 3, vertices))))
    clauses = {}
    for name, positive, negative, conclusion in implications(third, triples):
        if name == "desargues":
            required = {-variables[tuple(sorted(t))] for t in positive}
            alternatives = {v for t in (*negative, conclusion) if (v := variables.get(tuple(sorted(t)))) is not None}
            clauses[tuple(sorted(required | alternatives))] = None
    return list(clauses)


def apply_witnesses(clauses, variables, file):
    for line in file.read_text().splitlines():
        record = json.loads(line)
        triples = tuple(map(tuple, record["triples"]))
        expected = [(reason, tuple(clause)) for reason, clause in record["cuts"]]
        generated = desargues_clauses(triples, variables)
        if expected != [("desargues", clause) for clause in generated]:
            raise ValueError("A stored Desargues clause does not match its incidence witness")
        clauses.extend(generated)


def verify(task):
    row, folder, checker = task
    order, degree, slope = (row[key] for key in ("order", "degree", "slope"))
    cycles = tuple(map(int, row["support"].split("+")))
    nvars, clauses, variables = build(cycles, row["rows"], row["columns"], degree, slope,
                                    row["sign_width"], row["all_fixed_pappus"], row.get("target", 58))
    if "desargues_witnesses" in row:
        apply_witnesses(clauses, variables, folder / row["desargues_witnesses"])
    with TemporaryDirectory(prefix="orchard-sign-check-") as path:
        cnf = Path(path) / "case.cnf"
        with cnf.open("w", newline="\n") as stream:
            stream.write(f"p cnf {nvars} {len(clauses)}\n")
            for clause in clauses:
                stream.write(" ".join(map(str, (*clause, 0))) + "\n")
        if sha256(cnf.read_bytes()).hexdigest() != row["sha256"]:
            raise ValueError(f"CNF hash mismatch for {order}, degree {degree}, slope {slope}")
        with gzip.open(folder / row["proof"], "rb") as stream:
            proof = stream.read()
        if sha256(proof).hexdigest() != row["proof_sha256"]:
            raise ValueError("DRAT hash mismatch")
        drat = Path(path) / "proof.drat"
        drat.write_bytes(proof)
        run = subprocess.run([str(checker), str(cnf), str(drat)], check=True, capture_output=True, text=True)
        if "s VERIFIED" not in run.stdout.splitlines():
            raise ValueError("DRAT-trim did not verify this proof")
    return row.get("target", 58), row["support"], order, degree, slope


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ledger", type=Path)
    parser.add_argument("--drat-trim", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    records = [json.loads(line) for line in args.ledger.read_text().splitlines()]
    if not records:
        parser.error("The ledger contains no proofs")
    cases = defaultdict(set)
    tasks = [(row, args.ledger.parent, args.drat_trim.resolve()) for row in records]
    with ProcessPoolExecutor(args.jobs) as workers:
        for target, support, order, degree, slope in workers.map(verify, tasks):
            key = (target, support, order, degree)
            if slope in cases[key]:
                raise ValueError("Duplicate case in the ledger")
            cases[key].add(slope)
            print(f"Verified {target} lines, {support} order {order}, degree {degree}, slope {slope}", flush=True)
    print(f"Excluded {sum(signs == {-1, 1} for signs in cases.values())} order and degree pairs")


if __name__ == "__main__":
    main()
