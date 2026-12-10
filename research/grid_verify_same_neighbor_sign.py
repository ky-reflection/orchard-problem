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

from grid_same_neighbor_sign import build, fixed_order
from grid_positive_gaps import positive_gap_clause
from leave_incidence_sat import implications, model_table


def projective_clauses(triples, variables, rules):
    vertices = max(max(t) for t in variables) + 1
    used = {pair for triple in triples for pair in combinations(triple, 2)}
    edges = set(combinations(range(vertices), 2)) - used
    third = model_table(triples, variables,
                        dict(vertices=vertices, edges=edges, infinity_triple=tuple(range(vertices - 3, vertices))))
    clauses = {}
    for name, positive, negative, conclusion in implications(third, triples):
        if name in rules:
            required = {-variables[tuple(sorted(t))] for t in positive}
            alternatives = {v for t in (*negative, conclusion) if (v := variables.get(tuple(sorted(t)))) is not None}
            clauses.setdefault(tuple(sorted(required | alternatives)), name)
    return [(name, clause) for clause, name in clauses.items()]


def desargues_clauses(triples, variables):
    return [clause for _, clause in projective_clauses(triples, variables, {"desargues"})]


def apply_witnesses(clauses, variables, file, rules=("desargues",)):
    for line in file.read_text().splitlines():
        record = json.loads(line)
        triples = tuple(map(tuple, record["triples"]))
        expected = [(reason, tuple(clause)) for reason, clause in record["cuts"]]
        generated = projective_clauses(triples, variables, rules)
        if expected != generated:
            raise ValueError("Stored clauses do not match their projective incidence witness")
        clauses.extend(clause for _, clause in generated)


def algebraic_gap_clause(witness, x_ranks, y_ranks, slope, variables):
    from sympy import QQ, expand, groebner, linsolve, symbols

    finite = len(x_ranks)
    triples = tuple(map(tuple, witness["triples"]))
    rank_count = max(x_ranks) + 1
    gap_index = witness["gap"]
    if not 0 <= gap_index < 2 * (rank_count - 1) or not triples:
        raise ValueError("Invalid algebraic gap witness")
    x = symbols(f"x:{rank_count}")
    y = symbols(f"y:{rank_count}")
    points = tuple((x[i], y[j]) for i, j in zip(x_ranks, y_ranks))
    # Translation and a common positive scaling preserve the signed slope.
    linear = [x[0], y[0], x[1] - 1]
    determinants = []
    for triple in triples:
        a, b, c = triple
        if triple not in variables or b >= finite:
            raise ValueError("An algebraic gap witness references an invalid triple")
        ax, ay = points[a]
        bx, by = points[b]
        if c == finite + 2:
            linear.append((by - ay) - slope * (bx - ax))
        elif c < finite:
            cx, cy = points[c]
            determinants.append((bx - ax) * (cy - ay) - (by - ay) * (cx - ax))
        else:
            raise ValueError("An algebraic gap witness must use finite triples or diagonal ties")

    coordinates = (*x, *y)
    solution, = linsolve(linear, coordinates)
    substitutions = dict(zip(coordinates, solution))
    axis, gap = divmod(gap_index, rank_count - 1)
    coordinate = (x, y)[axis]
    difference = expand(substitutions[coordinate[gap + 1]] - substitutions[coordinate[gap]])
    if difference != 0:
        remaining = sorted(set().union(*(value.free_symbols for value in solution)), key=str)
        equations = [expand(polynomial.xreplace(substitutions)) for polynomial in determinants]
        basis = groebner(equations, *remaining, order="grevlex", domain=QQ)
        if basis.reduce(difference)[1] != 0:
            raise ValueError("The witness does not force its adjacent coordinate gap to vanish")
    return [-variables[triple] for triple in triples]


def verify(task):
    row, folder, checker = task
    order, degree, slope = (row[key] for key in ("order", "degree", "slope"))
    cycles = tuple(map(int, row["support"].split("+")))
    nvars, clauses, variables = build(cycles, row["rows"], row["columns"], degree, slope,
                                    row["sign_width"], row["all_fixed_pappus"], row.get("target", 58))
    if "desargues_witnesses" in row:
        apply_witnesses(clauses, variables, folder / row["desargues_witnesses"])
    if "projective_witnesses" in row:
        apply_witnesses(clauses, variables, folder / row["projective_witnesses"], {"desargues", "pappus"})
    if "algebraic_witnesses" in row:
        ranks = fixed_order(cycles, row["rows"], row["columns"], singleton=row.get("target", 58) == 58)
        for line in (folder / row["algebraic_witnesses"]).read_text().splitlines():
            clauses.append(algebraic_gap_clause(json.loads(line), *ranks, slope, variables))
    if "positive_gap_witnesses" in row:
        ranks = fixed_order(cycles, row["rows"], row["columns"], singleton=row.get("target", 58) == 58)
        for line in (folder / row["positive_gap_witnesses"]).read_text().splitlines():
            clauses.append(positive_gap_clause(json.loads(line), *ranks, slope, variables))
    with TemporaryDirectory(prefix="orchard-sign-check-") as path:
        cnf = Path(path) / "case.cnf"
        with cnf.open("w", encoding="ascii", newline="\n") as stream:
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
