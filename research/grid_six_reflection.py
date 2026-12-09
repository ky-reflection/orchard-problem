"""Certify a six-diagonal orbit whose equations force a reflection."""

import argparse
from csv import DictReader
from itertools import combinations
import json
from pathlib import Path
from time import monotonic

import sympy as sp
import z3

import grid_global
from grid_direction_symmetry import read_matching
from grid_real import cells_for, project
from grid_reflected_sector import half_sector
from grid_six_algebra_cuts import algebra_check
from grid_six_order_cone import impossible_triples, order_forms
from grid_six_order_sat import coordinate_labels
from grid_six_partial_saturation import build
from grid_six_wiring import coordinate_representatives


def reflection_model(cycles, mates, axes, timeout, alternate):
    image = tuple(i if mate < 0 else mate for i, mate in enumerate(mates))
    paired = [i for i, mate in enumerate(mates) if mate >= 0]
    pivot = paired[-1] if alternate else paired[0]
    cells = cells_for(cycles)
    projection = project(cells, pivot, mates)
    coordinates, _ = projection
    offset = coordinates[0][0] + coordinates[image[0]][1]
    for i, j in enumerate(image):
        x, y = coordinates[i]
        u, v = coordinates[j]
        if sp.expand(u + y - offset) or sp.expand(v + x - offset):
            raise ValueError("The diagonal equalities do not force the proposed reflection")

    choices = {}
    points = []
    solver = build(cycles, mates, None, timeout, False, alternate=alternate, midpoints=True,
                   projected=True, mode="complete", target=41, ordinary_degree_cap=4,
                   degree_cuts=True, linear_determinants=True, choices=choices, coordinates_out=points)
    for triple, literal in choices.items():
        partner = tuple(sorted(image[i] for i in triple))
        solver.add(literal == choices[partner] if partner in choices else z3.Not(literal))
    free = [i for i, mate in enumerate(mates) if mate < 0]
    if len(free) != 2 or any(cells[free[0]][i] == cells[free[1]][i] for i in (0, 1)):
        raise ValueError("The axis must join the two unmatched finite points")
    solver.add(z3.Bool(f"ordinary{free[0]}_{free[1]}"))

    for ranks in axes:
        if len(ranks) != 2 or any(len(order) != 7 or {cells[p][a] for p in order} != set(range(7))
                                  for a, order in enumerate(ranks)):
            raise ValueError("Each rank pair must order all rows and columns")
    solver.add(z3.Or(*(order_condition(points, ranks) for ranks in axes)))
    return solver, choices, points, projection, image, tuple(free)


def order_condition(points, ranks):
    return z3.And(*(points[a][axis] < points[b][axis] for axis, order in enumerate(ranks)
                    for a, b in zip(order, order[1:])))


def falling_sector(labels, ranks):
    indexes = [{labels[p][a]: i for i, p in enumerate(order)} for a, order in enumerate(ranks)]
    positions = [tuple(indexes[a][label] for a, label in enumerate(point)) for point in labels]
    entering = tuple(sorted(range(14), key=lambda p: positions[p][:2]))
    leaving = tuple(sorted(range(14), key=lambda p: positions[p][1::-1]))
    for (x, y, d), (u, v, e) in combinations(positions, 2):
        if x != u and y != v and d != e and (x - u) * (y - v) > 0:
            return None
    return entering, leaving


def certify(cycles, mates, axes, timeout, alternate, exhaustive):
    solver, choices, points, projection, image, axis_pair = reflection_model(
        cycles, mates, axes, timeout, alternate)
    coordinates, _ = projection
    forms = order_forms(coordinates)
    variables, forbidden = grid_global.prepare_projection(projection)
    determinants = grid_global.determinants(coordinates)
    labels = coordinate_labels(cycles, mates)
    representatives = coordinate_representatives(labels)
    checked = []
    while (verdict := solver.check()) == z3.sat:
        model = solver.model()
        ranks = tuple(tuple(sorted(order, key=lambda p: model.eval(points[p][a]).as_fraction()))
                      for a, order in enumerate(representatives))
        condition = order_condition(points, ranks)
        impossible = impossible_triples(forms, ranks, choices)
        if impossible is None:
            raise ArithmeticError("The exact rank chamber cannot have an empty interior")
        solver.push()
        solver.add(condition, *(z3.Not(choices[t]) for t in impossible))
        cone_result = solver.check()
        solver.pop()
        record = dict(ranks=ranks, impossible_triples=len(impossible), patterns=[])
        checked.append(record)
        if cone_result != z3.unsat:
            sector = falling_sector(labels, ranks)
            if sector is None:
                return "sector_open", checked
            possible = choices.keys() - set(impossible)
            for triples in half_sector(*sector, image, axis_pair, possible, sleep_sets=not exhaustive):
                reason = algebra_check(triples, variables, forbidden, determinants,
                                       target=41, fixed=21)
                record["patterns"].append(dict(triples=triples, reason=reason))
                if reason is None:
                    return "algebra_open", checked
            record["patterns"].sort(key=lambda pattern: pattern["triples"])
        solver.add(z3.Not(condition))
    return str(verdict), checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbits", type=Path)
    parser.add_argument("--orbit", required=True, type=int)
    parser.add_argument("--ranks", required=True, type=Path)
    parser.add_argument("--replay", type=Path, help="recompute a certificate with SymPy and a different pivot")
    parser.add_argument("--exhaustive", action="store_true", help="enumerate all crossing orders")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--timeout", type=int, default=30000)
    args = parser.parse_args()
    start = monotonic()
    with args.orbits.open() as stream:
        cycles, mates = read_matching(next(row for i, row in enumerate(DictReader(stream)) if i == args.orbit))
    with args.ranks.open() as stream:
        axes = next(row["axis_orders"] for row in map(json.loads, stream) if row["orbit"] == args.orbit)
    if args.replay:
        source = json.loads(args.replay.read_text())
        if source["orbit"] != args.orbit or source["axis_orders"] != axes or source["status"] != "unsat":
            raise ValueError("The completed proof must match the retained rank orders")
        grid_global.native_groebner = None
    status, chambers = certify(cycles, mates, axes, args.timeout, bool(args.replay), args.exhaustive)
    result = dict(orbit=args.orbit, pivot=None, target=41, mode="reflection_sector", status=status,
                  seconds=round(monotonic() - start, 3), axis_orders=axes,
                  chambers=sorted(chambers, key=lambda chamber: chamber["ranks"]))
    patterns = sum(len(chamber["patterns"]) for chamber in chambers)
    if args.replay:
        result.update(verified_orders=len(chambers), verified_patterns=patterns, exhaustive=args.exhaustive)
    args.output.write_text(json.dumps(result, sort_keys=True) + "\n")
    print(status, len(chambers), patterns, result["seconds"])
    if status != "unsat":
        raise SystemExit(1)


if __name__ == "__main__":
    main()
