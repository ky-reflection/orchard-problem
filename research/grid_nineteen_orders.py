"""Check the finite pair cover at 53 lines in a fixed pair of grid orders."""

import argparse
from collections import defaultdict
from csv import DictReader
from itertools import combinations
import json
from pathlib import Path

import z3

from grid_real import cells_for


def check_order(cells, row_order, column_order, skipped, limit):
    degree_cap = 4 if skipped == 4 else 2
    solver = z3.SolverFor("QF_LRA")
    solver.set(timeout=limit)
    width = len(row_order)
    x = [z3.Real(f"x{i}") for i in range(width)]
    y = [z3.Real(f"y{i}") for i in range(width)]
    orders = [dict((label, i) for i, label in enumerate(order)) for order in (row_order, column_order)]
    ranks = [tuple(order[label] for order, label in zip(orders, cell)) for cell in cells]
    points = [(x[a], y[b], x[a] - y[b]) for a, b in cells]
    for coordinates, order in ((x, row_order), (y, column_order)):
        solver.add(coordinates[order[0]] == 0)
        solver.add(*(coordinates[b] - coordinates[a] >= 1 for a, b in zip(order, order[1:])))

    covered = defaultdict(list)
    eligible = {}
    diagonals = defaultdict(list)
    ordinary = defaultdict(list)
    ordinary_edges = []
    for a, b in combinations(range(len(cells)), 2):
        (ar, ac), (br, bc) = ranks[a], ranks[b]
        if ar == br or ac == bc:
            continue
        eligible[a, b] = (ar - br) * (ac - bc) > 0
        line = z3.Bool(f"o{a}_{b}")
        covered[a, b].append(line)
        ordinary_edges.append(line)
        ordinary[a].append(line)
        ordinary[b].append(line)
        if eligible[a, b]:
            mate = z3.Bool(f"d{a}_{b}")
            solver.add(mate == (points[a][2] == points[b][2]))
            covered[a, b].append(mate)
            diagonals[a].append(mate)
            diagonals[b].append(mate)

    unpaired = [z3.Bool(f"u{i}") for i in range(len(cells))]
    saturated = [z3.Bool(f"s{i}") for i in range(len(cells))]
    for i, u in enumerate(unpaired):
        solver.add(z3.PbEq([(mate, 1) for mate in [u, *diagonals[i]]], 1))
        degree = [(edge, 1) for edge in [u, *ordinary[i]]]
        solver.add(saturated[i] == z3.PbEq(degree, 0))
        solver.add(z3.Or(saturated[i], *(z3.PbEq(degree, d) for d in range(2, degree_cap + 1, 2))))
    solver.add(z3.PbEq([(u, 1) for u in unpaired], skipped))
    solver.add(z3.PbEq([(edge, 1) for edge in ordinary_edges], 12 - skipped))

    forbid_saturated_triple = skipped == 2
    if forbid_saturated_triple:
        for a, b in combinations(range(len(cells)), 2):
            if (a, b) not in eligible:
                solver.add(z3.Or(z3.Not(saturated[a]), z3.Not(saturated[b])))

    choices = {}
    for triple in combinations(range(len(cells)), 3):
        edges = tuple(combinations(triple, 2))
        if any(edge not in eligible for edge in edges) or len({eligible[e] for e in edges}) != 1:
            continue
        a, b, c = sorted(triple, key=lambda p: ranks[p][0])
        picked = z3.Bool("t" + "_".join(map(str, triple)))
        choices[triple] = picked
        for edge in edges:
            covered[edge].append(picked)
        av, bv, cv = (points[i] for i in (a, b, c))
        d_first, d_last = bv[2] - av[2], cv[2] - bv[2]
        positive_d = z3.And(d_first > 0, d_last > 0)
        negative_d = z3.And(d_first < 0, d_last < 0)
        requirements = [z3.Or(positive_d, negative_d)]
        if forbid_saturated_triple:
            requirements.append(z3.Not(z3.And(*(saturated[i] for i in triple))))
        x_mid, y_mid, d_mid = (2 * middle - start - end for start, middle, end in zip(av, bv, cv))
        if eligible[edges[0]]:
            requirements.extend(((x_mid < 0) == (y_mid < 0), (x_mid > 0) == (y_mid > 0)))
        else:
            requirements.extend(((x_mid < 0) == (y_mid > 0), (x_mid > 0) == (y_mid < 0)))
        requirements.extend(((x_mid < 0) == z3.If(positive_d, d_mid < 0, d_mid > 0),
                             (x_mid > 0) == z3.If(positive_d, d_mid > 0, d_mid < 0)))
        solver.add(z3.Implies(picked, z3.And(*requirements)))
    for choices_for_pair in covered.values():
        solver.add(z3.PbEq([(choice, 1) for choice in choices_for_pair], 1))
    verdict = solver.check()
    result = dict(status=str(verdict), triple_choices=len(choices))
    if verdict == z3.sat:
        model = solver.model()
        result["values"] = [[str(model.eval(v)) for v in axis] for axis in (x, y)]
        result["triples"] = [t for t, literal in choices.items() if z3.is_true(model.eval(literal))]
    if verdict == z3.unknown:
        result["reason"] = solver.reason_unknown()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("support")
    parser.add_argument("candidates", type=Path)
    parser.add_argument("--skipped", type=int, required=True, choices=(0, 2, 4))
    parser.add_argument("--timeout", type=int, default=60000)
    args = parser.parse_args()
    cycles = tuple(map(int, args.support.split("+")))
    if sum(cycles) != 8 or min(cycles) < 2:
        parser.error("An eight-row grid support is required")
    cells = cells_for(cycles)
    with args.candidates.open() as stream:
        for row in DictReader(stream):
            if row["status"] not in ("possible", "budget"):
                raise ValueError("The input must contain retained orders")
            x, y = (tuple(map(int, row[axis].split())) for axis in ("rows", "columns"))
            if sorted(x) != list(range(8)) or sorted(y) != list(range(8)):
                raise ValueError("Each order must permute all eight labels")
            for reflected, column_order in enumerate((y, y[::-1])):
                result = check_order(cells, x, column_order, args.skipped, args.timeout)
                result.update(order=int(row["order"]), reflected=reflected)
                print(json.dumps(result, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
