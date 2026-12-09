"""Test all five pivot triples together for individual diagonal matchings."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from csv import reader
from itertools import combinations
import json
import random
import subprocess

import sympy as sp


def cells_for(cycles):
    cells = []
    start = 0
    for length in cycles:
        for index in range(length):
            cells.extend(
                ((start + index, start + index), (start + index, start + (index + 1) % length))
            )
        start += length
    return cells


def project(cells, pivot, mates):
    width = len(cells) // 2
    x = sp.symbols(f"x0:{width}")
    y = sp.symbols(f"y0:{width}")
    diagonal = [x[i] - y[j] for i, j in cells]
    ox, oy = cells[pivot]
    dx, _ = cells[mates[pivot]]
    equations = [x[ox], y[oy], x[dx] - 1]
    for a, b in enumerate(mates):
        if b > a:
            equations.append(diagonal[a] - diagonal[b])
    solutions = sp.linsolve(equations, x + y)
    if not solutions:
        return None
    solution, = solutions
    points = [(solution[i], solution[width + j]) for i, j in cells]
    diagonals = [a - b for a, b in points]
    forbidden = {
        a - b
        for coordinates in (solution[:width], solution[width:])
        for a, b in combinations(coordinates, 2)
    }
    forbidden.update(
        a - b
        for i, a in enumerate(diagonals)
        for j, b in enumerate(diagonals[:i])
        if mates[i] != j
    )
    if 0 in forbidden:
        return None
    return points, forbidden


def instances(samples, seed):
    rng = random.Random(seed)
    for cycles in ((7,), (2, 5), (3, 4), (2, 2, 3)):
        cells = cells_for(cycles)
        for length in dict.fromkeys(cycles):
            pivot = 2 * sum(cycles[:cycles.index(length)])
            for singles in (0, 2):
                seen = set()
                while len(seen) < samples:
                    remaining = [i for i in range(14) if i != pivot]
                    rng.shuffle(remaining)
                    paired = [pivot] + remaining[:13 - singles]
                    mates = [-1] * 14
                    for a, b in zip(paired[::2], paired[1::2]):
                        mates[a] = b
                        mates[b] = a
                    key = tuple(mates)
                    if key in seen or any(
                        a >= 0 and (cells[a][0] == cells[b][0] or cells[a][1] == cells[b][1])
                        for b, a in enumerate(mates)
                    ):
                        continue
                    projected = project(cells, pivot, mates)
                    if projected is None:
                        continue
                    seen.add(key)
                    record = dict(cycles=cycles, pivot=pivot, singles=singles, mates=mates)
                    yield record, cells, projected


def smt(expr):
    if expr.is_Symbol:
        return str(expr)
    if expr.is_Rational:
        numerator = str(abs(expr.p))
        value = numerator if expr.q == 1 else f"(/ {numerator} {expr.q})"
        return f"(- {value})" if expr.p < 0 else value
    if expr.func in (sp.Add, sp.Mul):
        operator = "+" if expr.func is sp.Add else "*"
        return f"({operator} {' '.join(map(smt, expr.args))})"
    if expr.is_Pow and expr.exp.is_Integer and expr.exp > 0:
        factors = " ".join([smt(expr.base)] * int(expr.exp))
        return f"(* {factors})"
    raise ValueError(expr)


def pairings(nodes, edges):
    if not nodes:
        yield ()
        return
    first = nodes[0]
    for index, other in enumerate(nodes[1:], 1):
        if (first, other) in edges:
            for tail in pairings(nodes[1:index] + nodes[index + 1:], edges):
                yield ((first, other),) + tail


def input_text(cells, pivot, mates, points, forbidden, timeout, split=False):
    ox, oy = cells[pivot]
    nodes = [i for i, (x, y) in enumerate(cells) if i != mates[pivot] and x != ox and y != oy]
    edges = {}
    for a, b in combinations(nodes, 2):
        if mates[a] != b and all(u != v for u, v in zip(cells[a], cells[b])):
            ax, ay = points[a]
            bx, by = points[b]
            edges[a, b] = ax * by - bx * ay
    symbols = sorted(set.union(*(v.free_symbols for point in points for v in point)), key=str)
    lines = ["(set-logic QF_NRA)", f"(set-option :timeout {timeout})"]
    lines.extend(f"(declare-const {name} Real)" for name in symbols)
    lines.extend(f"(assert (not (= {smt(expr)} 0)))" for expr in sorted(forbidden, key=str))
    for (a, b), polynomial in edges.items():
        lines.append(f"(define-fun e{a}_{b} () Bool (= {smt(polynomial)} 0))")
    if split:
        matchings = list(pairings(nodes, edges))
        for matching in matchings:
            lines.append("(push)")
            for a, b in edges:
                atom = f"e{a}_{b}"
                lines.append(f"(assert {atom})" if (a, b) in matching else f"(assert (not {atom}))")
            lines.extend(("(check-sat-using qfnra-nlsat)", "(pop)"))
        return "\n".join(lines) + "\n", matchings
    for i in nodes:
        neighbors = [f"e{a}_{b}" for a, b in edges if i == a or i == b]
        lines.append(f"(assert (or {' '.join(neighbors)}))" if neighbors else "(assert false)")
        for first, second in combinations(neighbors, 2):
            lines.append(f"(assert (not (and {first} {second})))")
    lines.append("(check-sat-using qfnra-nlsat)")
    return "\n".join(lines) + "\n", None


def run(instance, solver, timeout, split):
    record, cells, projected = instance
    points, forbidden = projected
    query, matchings = input_text(cells, record["pivot"], record["mates"], points, forbidden, timeout, split)
    count = len(matchings) if split else 1
    if count == 0:
        return record | {"status": "unsat", "checks": 0}
    try:
        process = subprocess.run(
            [solver, "-in", "-smt2"], input=query, text=True, capture_output=True,
            timeout=count * timeout / 1000 + 10,
        )
    except subprocess.TimeoutExpired:
        return record | {"status": "timeout"}
    lines = process.stdout.splitlines()
    cancelled = '(error "tactic failed: canceled")'
    statuses = ["unknown" if line == cancelled else line for line in lines]
    if ((process.returncode and cancelled not in lines) or len(statuses) != count
            or not set(statuses) <= {"sat", "unsat", "unknown"} or process.stderr):
        raise RuntimeError(process.stdout + process.stderr)
    status = "sat" if "sat" in statuses else "unknown" if "unknown" in statuses else "unsat"
    if split:
        record = record | {
            "checks": {key: statuses.count(key) for key in sorted(set(statuses))},
            "sat_matchings": [match for match, status in zip(matchings, statuses) if status == "sat"],
        }
    return record | {"status": status}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=4, help="number per pivot location and singles count")
    parser.add_argument("--seed", type=int, default=17)
    parser.add_argument("--timeout", type=int, default=10000, help="per-query limit in milliseconds")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--solver", default="z3")
    parser.add_argument("--rejected", type=argparse.FileType(), help="a CSV from grid_joint stderr")
    parser.add_argument("--split", action="store_true", help="check each five-pair matching separately")
    args = parser.parse_args()
    with ThreadPoolExecutor(args.jobs) as pool:
        if args.rejected is None:
            cases = list(instances(args.samples, args.seed))
        else:
            cases = []
            for name, pivot, singles, *mate_fields in reader(args.rejected):
                cycles = tuple(map(int, name.split("+")))
                pivot, singles = int(pivot), int(singles)
                mates = list(map(int, mate_fields))
                cells = cells_for(cycles)
                projected = project(cells, pivot, mates)
                if projected is None:
                    raise ValueError(f"Rejected CSV case must have a linearly feasible diagonal matching: {mates}")
                cases.append((dict(cycles=cycles, pivot=pivot, singles=singles, mates=mates), cells, projected))
        for result in pool.map(lambda case: run(case, args.solver, args.timeout, args.split), cases):
            print(json.dumps(result, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
