"""Use another necessary saturated point in a remaining seven-diagonal branch."""

import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
import gzip
from itertools import combinations
import json
from pathlib import Path
import signal

import sympy as sp

from grid_algebra import normalized
from grid_global import (Deadline, certify_threshold, determinants, dimension, finite_components,
                         groebner, interrupt, pivot_matchings, prepare_projection, saturate)
from grid_orbit_search import excluded, incidence_filter, tasks_for
from grid_real import cells_for, project


def possible_completions(cells, mates, pivot):
    x, y = cells[pivot]
    vertices = tuple(i for i, (a, b) in enumerate(cells) if x != a and y != b and mates[pivot] != i)
    edges = tuple((a, b, tuple(sorted((pivot, a, b)))) for a, b in combinations(vertices, 2)
                  if mates[a] != b and all(u != v for u, v in zip(cells[a], cells[b])))
    return vertices, edges


def prove_no_saturated(basis, forbidden, triples, vertices, edges, fixed, stats):
    """Slice on a required pair through the proposed second saturated point."""
    stats["nodes"] += 1
    if list(basis) == [1]:
        return True
    nonzero = {normalized(basis.reduce(f)[1], basis.gens) for f in forbidden}
    if 0 in nonzero:
        return True
    if basis.is_zero_dimensional:
        components, complete = finite_components(basis, forbidden, triples, list(basis), fixed)
        return complete and all((component["three_point_lines"] or 0) < 42 for component in components)

    unused = set(vertices)
    candidates = []
    for a, b, triple in edges:
        residue = normalized(basis.reduce(triples[triple])[1], basis.gens)
        if residue == 0:
            if a not in unused or b not in unused:
                return True
            unused.difference_update((a, b))
        elif residue not in nonzero:
            candidates.append((a, b, residue))
    if not unused:
        return certify_threshold(basis, forbidden, triples, fixed, 42, stats)

    choices = defaultdict(set)
    for a, b, equation in candidates:
        if a in unused and b in unused:
            choices[a].add(equation)
            choices[b].add(equation)
    available = min((choices[i] for i in sorted(unused)), key=len)
    for equation in sorted(available, key=lambda p: (sp.total_degree(p), str(p))):
        section, _ = saturate(groebner([*basis, equation], basis.gens), forbidden)
        stats["slices"] = stats.get("slices", 0) + 1
        if not prove_no_saturated(section, forbidden, triples, vertices, edges, fixed, stats):
            return False
    return True


def separated_axes(cells, points):
    return all(len({cells[p][axis] for p in points}) == len(points) for axis in (0, 1))


def saturation_sets(cells, possible, pivot, known):
    others = sorted(set(possible) - {pivot})
    for group in combinations(others, 4):
        selected = frozenset((*group, pivot))
        if separated_axes(cells, selected) and all(not selected.issuperset(triple) for triple in known):
            yield selected


def branch_certificate(orbit, pivot, branch, cells, mates, projection, matching, inferred, possible):
    points, _ = projection
    variables, forbidden = prepare_projection(projection)
    triples = determinants(points)
    known = [*(tuple(sorted((pivot, a, b))) for a, b in matching), *(t for t in inferred if t in triples)]
    equations = [triples[t] for t in known]
    basis, _ = saturate(groebner(equations, variables), forbidden)
    current_dimension = dimension(basis)
    stats = {"nodes": 0, "pair_cuts": 0, "slices": 0}
    excluded = set()
    singles = mates.count(-1)
    fixed = 22 - singles // 2
    groups = list(saturation_sets(cells, possible, pivot, known)) if singles else None
    others = set(possible) - {pivot}
    for other in sorted(others, key=lambda p: (-sum(p in s for s in groups), p) if singles else p):
        if singles and not groups:
            break
        vertices, edges = possible_completions(cells, mates, other)
        if prove_no_saturated(basis, forbidden, triples, vertices, edges, fixed, stats):
            excluded.add(other)
            if singles:
                groups = [group for group in groups if other not in group]
        if not singles and len(possible) - len(excluded) < 4:
            break
    impossible = not groups if singles else len(possible) - len(excluded) < 4
    return {"orbit": orbit, "pivot": pivot, "branch": branch, "possible_saturated": sorted(possible),
            "other_points_excluded": sorted(excluded), "excludes_42": impossible,
            "dimension": current_dimension, **stats}


def solve(task, branch, inferred, possible, prior, timeout):
    orbit, pivot = task["orbit"], task["pivot"]
    cells = cells_for(task["cycles"])
    mates = task["mates"]
    projected = project(cells, pivot, mates)
    matching = list(pivot_matchings(cells, pivot, mates))[branch]
    signal.signal(signal.SIGALRM, interrupt)
    signal.setitimer(signal.ITIMER_REAL, timeout)
    try:
        record = branch_certificate(orbit, pivot, branch, cells, mates, projected, matching, inferred, possible)
    except Deadline:
        record = {"orbit": orbit, "pivot": pivot, "branch": branch, "excludes_42": False, "timeout": True}
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    return record | {"matching": matching, "known_pivots": prior, "points": task["points"]}


def covered(remaining, cells, singles):
    return (not any(separated_axes(cells, points) for points in combinations(remaining, 5)) if singles
            else len(remaining) < 4)


def choices_for(orbits, archive):
    opener = gzip.open if archive.suffix == ".gz" else open
    records = defaultdict(list)
    with opener(archive, "rt") as stream:
        for line in stream:
            row = json.loads(line)
            records[row["orbit"], row["pivot"]].append(row)
    groups = defaultdict(list)
    for task in tasks_for(orbits, {orbit for orbit, _ in records}, True):
        groups[task["orbit"]].append(task)
    for orbit, tasks in groups.items():
        prior = []
        pending = []
        cells = cells_for(tasks[0]["cycles"])
        mates = tasks[0]["mates"]
        singles = tasks[0]["singles"]
        for task in tasks:
            pivot = task["pivot"]
            rows = records.get((orbit, pivot))
            if rows is None:
                continue
            if sorted(r["branch"] for r in rows) != list(range(task["branches"])):
                raise ValueError("A prior pivot does not cover its whole matching enumeration")
            pairings = list(pivot_matchings(cells, pivot, task["mates"]))
            if any(tuple(map(tuple, r["matching"])) != pairings[r["branch"]] for r in rows):
                raise ValueError("A prior pivot uses a different matching enumeration")
            unresolved = [r["branch"] for r in rows if not excluded(r)]
            if unresolved:
                pending.append((len(unresolved), pivot, task, unresolved))
            else:
                prior.append(task)
        points = {p for task in prior for p in task["points"]}
        possible = {p for p, mate in enumerate(mates) if mate >= 0} - points
        if covered(possible, cells, singles):
            continue
        candidates = [case for case in pending if covered(possible - set(case[2]["points"]), cells, singles)]
        if candidates:
            _, _, task, unresolved = min(candidates)
            yield task, unresolved, sorted(possible), [t["pivot"] for t in prior]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbits", type=Path)
    parser.add_argument("branch_archive", type=Path)
    parser.add_argument("--incidence", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--timeout", type=float, default=25)
    args = parser.parse_args()
    choices = list(choices_for(args.orbits, args.branch_archive))
    incidences = incidence_filter(args.incidence.resolve(), [task for task, *_ in choices])
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(solve, task, branch, incidences[task["orbit"], task["pivot"]][branch][1],
                               possible, prior, args.timeout)
                   for task, branches, possible, prior in choices for branch in branches]
        for future in as_completed(futures):
            print(json.dumps(future.result(), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
