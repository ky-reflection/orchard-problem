"""Reduce the two six-parameter seven-diagonal classes to curves."""

import argparse
from csv import DictReader
from itertools import combinations
import json
from pathlib import Path

import sympy as sp

from classical_extensions import cross, dot
from grid_algebra import normalized
from grid_direction_symmetry import axis_matchings, read_matching
from grid_global import determinants, prepare_projection
from grid_orbit_search import automorphisms
from grid_real import cells_for, project


def move(matching, image):
    return tuple(sorted(tuple(sorted(image[i] for i in edge)) for edge in matching))


def analyze(index, row):
    cycles, mates = read_matching(row)
    assert cycles == (2, 2, 3)
    assert all((i < 8) == (mate < 8) for i, mate in enumerate(mates))
    cells = cells_for(cycles)
    points, forbidden = project(cells, 0, mates)
    _, forbidden = prepare_projection((points, forbidden))
    box_variables = tuple(sorted(set().union(*(v.free_symbols for p in points[:8] for v in p)), key=str))
    box_forbidden = {
        normalized(f, box_variables) for f in forbidden
        if f.free_symbols and f.free_symbols <= set(box_variables)
    }
    assert len(box_variables) == 2

    # The six cells have the same hexagonal parametrization in both frames.
    x, y = points[8]
    u, v = points[9][1] - y, points[11][1] - points[9][1]
    expected = [(x, y), (x, y + u), (x + u + v, y + u), (x + u + v, y + u + v),
                (x + v, y + u + v), (x + v, y)]
    assert all(sp.expand(a - b) == 0 for p, q in zip(points[8:], expected) for a, b in zip(p, q))
    actual = determinants(points)
    assert sp.expand(actual[8, 10, 12] - (u*u + u*v + v*v)) == 0
    assert sp.expand(actual[9, 11, 13] + (u*u + u*v + v*v)) == 0

    box = [(*point, sp.S.One) for point in points[:8]]
    edges = {
        (i, j): cross(box[i], box[j]) for i, j in combinations(range(8), 2)
        if mates[i] != j and all(a != b for a, b in zip(cells[i], cells[j]))
    }
    assert len(edges) == 16
    exceptional = {}
    identities = set()
    total = 0
    for matching in combinations(edges, 3):
        if len(set(sum(matching, ()))) != 6:
            continue
        total += 1
        a, b, c = matching
        point = tuple(sp.expand(v) for v in cross(edges[a], edges[b]))
        if point[2] == 0:
            continue
        incidence = sp.expand(dot(point, edges[c]))
        if incidence == 0:
            identities.add(tuple(sp.cancel(v / point[2]) for v in point[:2]))
            continue
        factors = {normalized(f, box_variables) for f, _ in sp.factor_list(incidence, box_variables)[1]}
        active = {f for f in factors - box_forbidden if sp.rem(point[2], f, *box_variables) != 0}
        if active:
            exceptional[matching] = active
    assert len(identities) == 1
    center = (*identities.pop(), sp.S.One)
    center_edges = [edge for edge, line in edges.items() if sp.cancel(dot(center, line)) == 0]
    assert len(center_edges) == 4 and len(set(sum(center_edges, ()))) == 8

    group = tuple(automorphisms((*axis_matchings(cycles), mates)))
    assert {g[8] for g in group} == set(range(8, 14))
    stabilizer = [g for g in group if g[8] == 8]
    assert all(move(matching, g) in exceptional for matching in exceptional for g in stabilizer)
    representatives = sorted({min(move(matching, g) for g in stabilizer) for matching in exceptional})
    return {
        "orbit": index,
        "box_parameters": list(map(str, box_variables)),
        "three_edge_matchings": total,
        "conditional_matchings": len(exceptional),
        "center": list(map(str, center)),
        "center_edges": center_edges,
        "representatives": [
            {"edges": matching, "concurrency_factors": sorted(map(str, exceptional[matching]))}
            for matching in representatives
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbits", type=Path)
    args = parser.parse_args()
    with args.orbits.open() as stream:
        rows = list(DictReader(stream))
    print(json.dumps([analyze(index, rows[index]) for index in (29, 42)], indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
