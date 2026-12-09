"""Learn exact determinant obstructions from order-feasible grid models."""

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from csv import DictReader
import gzip
from itertools import combinations
import json
from pathlib import Path
import signal
from time import monotonic

import z3

from grid_direction_symmetry import axis_matchings, read_matching
from grid_global import (Deadline, determinants, finite_components, groebner, interrupt,
                         prepare_projection, saturate)
from grid_real import cells_for, project
from grid_orbit_search import automorphisms
from grid_six_partial_saturation import build, canonical_incidence


def obvious_obstruction(basis, forbidden):
    if list(basis) == [1]:
        return "unit"
    if any(basis.reduce(f)[1] == 0 for f in forbidden):
        return "coincidence"
    return None


def algebra_check(triples, variables, forbidden, equations, check_finite=True, invert=True,
                  target=42, fixed=21):
    basis = groebner([equations[t] for t in triples], variables)
    obstruction = obvious_obstruction(basis, forbidden)
    if obstruction is not None or not check_finite:
        return obstruction
    if invert and not basis.is_zero_dimensional:
        basis, _ = saturate(basis, forbidden)
        obstruction = obvious_obstruction(basis, forbidden)
        if obstruction is not None:
            return obstruction
    if basis.is_zero_dimensional:
        components, complete = finite_components(basis, forbidden, equations, list(basis), fixed)
        if complete and all((component["three_point_lines"] or 0) < target for component in components):
            return "line_bound"
    return None


def local_obstruction(model, used, checked):
    saturated = [a for a in range(14) if z3.is_true(model.eval(z3.Bool(f"s{a}"), model_completion=True))]
    pencils = [frozenset(t for t in used if a in t) for a in saturated]
    pairs = sorted({tuple(sorted(a | b)) for a, b in combinations(pencils, 2)}, key=lambda p: (len(p), p))
    for triples in [*(tuple(sorted(pencil)) for pencil in pencils), *pairs[:3]]:
        if not triples:
            continue
        proof = checked(triples)
        if proof is not None:
            return triples, proof
    return None


def small_core(triples, variables, forbidden, equations):
    pending = sorted(triples)
    skip = max(1, len(pending) // 3)
    while skip:
        start = 0
        while start < len(pending):
            reduced = pending[:start] + pending[start + skip:]
            if reduced and algebra_check(reduced, variables, forbidden, equations, check_finite=False):
                pending = reduced
            else:
                start += skip
        skip //= 2
    return pending


def projected_equations(cycles, mates):
    cells = cells_for(cycles)
    pivot = next(a for a, mate in enumerate(mates) if mate >= 0)
    projection = project(cells, pivot, mates)
    variables, forbidden = prepare_projection(projection)
    return variables, forbidden, determinants(projection[0])


def add_cut(solver, choices, triples, group):
    images = {tuple(sorted(tuple(sorted(g[p] for p in triple)) for triple in triples)) for g in group}
    for image in images:
        solver.add(z3.Or(*(z3.Not(choices[t]) for t in image)))


def symmetry_group(cycles, mates, enabled):
    if enabled:
        return tuple(automorphisms((*axis_matchings(cycles), mates)))
    return (tuple(range(14)),)


def test(orbit, cycles, mates, per_query, seconds, models, mode, seeds=(), midpoints=False, symmetry=False,
         target=42, incidence_symmetry=False):
    start = monotonic()
    choices = {}
    solver = build(cycles, mates, None, per_query, False, midpoints=midpoints,
                   projected=True, mode=mode, choices=choices, target=target)
    if incidence_symmetry:
        canonical_incidence(solver, cycles, mates, choices)
    variables, forbidden, equations = projected_equations(cycles, mates)
    group = symmetry_group(cycles, mates, symmetry)
    fixed = 22 - mates.count(-1) // 2
    cuts = []
    cache = {}

    def checked(triples):
        if triples not in cache:
            cache[triples] = algebra_check(triples, variables, forbidden, equations, invert=False)
        return cache[triples]

    def result(status, **details):
        return dict(orbit=orbit, status=status, cuts=cuts, mode=mode, midpoints=midpoints, symmetry=symmetry,
                    target=target, incidence_symmetry=incidence_symmetry,
                    seconds=round(monotonic() - start, 4), **details)

    signal.signal(signal.SIGALRM, interrupt)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        for cut in seeds:
            triples = [tuple(t) for t in cut["triples"]]
            if algebra_check(triples, variables, forbidden, equations, check_finite=cut["reason"] == "line_bound",
                             target=target, fixed=fixed) is None:
                raise ValueError(f"Unable to verify a prior algebraic obstruction for orbit {orbit}")
            add_cut(solver, choices, triples, group)
            cuts.append(cut)
        for _ in range(models):
            verdict = solver.check()
            if verdict == z3.unsat:
                return result("unsat")
            if verdict == z3.unknown:
                return result("order_budget", reason=solver.reason_unknown())
            model = solver.model()
            used = [t for t, literal in choices.items() if z3.is_true(model.eval(literal, model_completion=True))]
            local = local_obstruction(model, used, checked)
            if local is None:
                obstruction = algebra_check(used, variables, forbidden, equations, target=target, fixed=fixed)
                if obstruction is None:
                    return result("algebra_open", triples=used)
            else:
                used, obstruction = local
            if obstruction in ("unit", "coincidence"):
                used = small_core(used, variables, forbidden, equations)
                obstruction = algebra_check(used, variables, forbidden, equations, check_finite=False)
                if obstruction is None:
                    raise ArithmeticError("Core reduction lost its obstruction")
            add_cut(solver, choices, used, group)
            cuts.append(dict(triples=used, reason=obstruction))
        return result("model_budget")
    except Deadline:
        return result("time")
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)


def verify(record, cycles, mates, timeout, mode):
    import grid_global

    grid_global.native_groebner = None
    target = record.get("target", 42)
    fixed = 22 - mates.count(-1) // 2
    variables, forbidden, equations = projected_equations(cycles, mates)
    choices = {}
    solver = build(cycles, mates, None, timeout, False, alternate=True, projected=True,
                   mode=record.get("mode", mode), choices=choices, midpoints=record.get("midpoints", False),
                   target=target)
    if record.get("incidence_symmetry"):
        canonical_incidence(solver, cycles, mates, choices)
    group = symmetry_group(cycles, mates, record.get("symmetry", False))
    for cut in record["cuts"]:
        triples = [tuple(t) for t in cut["triples"]]
        obstruction = algebra_check(triples, variables, forbidden, equations,
                                    check_finite=cut["reason"] == "line_bound", target=target, fixed=fixed)
        if obstruction is None:
            raise ValueError(f"Unable to verify an algebraic obstruction for orbit {record['orbit']}")
        add_cut(solver, choices, triples, group)
    status = solver.check()
    row = dict(orbit=record["orbit"], pivot=None, status=str(status), verified_cuts=len(record["cuts"]))
    if "target" in record:
        row["target"] = target
    if status == z3.sat:
        raise ValueError(f"Verification found a feasible order for orbit {record['orbit']}")
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbits", type=Path)
    parser.add_argument("--orbit", type=int, action="append")
    parser.add_argument("--selection-file", type=Path, help="one orbit index per line")
    parser.add_argument("--verify", type=Path, help="replay exclusions in a prior JSONL run")
    parser.add_argument("--seed-cuts", type=Path, action="append", default=[])
    parser.add_argument("--midpoints", action="store_true")
    parser.add_argument("--symmetry", action="store_true", help="exclude every relabeling of each algebraic cut")
    parser.add_argument("--incidence-symmetry", action="store_true")
    parser.add_argument("--timeout", type=int, default=6000, help="milliseconds per order query")
    parser.add_argument("--seconds", type=float, default=35, help="total seconds per orbit")
    parser.add_argument("--models", type=int, default=100)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--mode", choices=("partial", "balanced", "complete"), default="balanced")
    parser.add_argument("--target", type=int, choices=(41, 42), default=42)
    args = parser.parse_args()
    selected = set(args.orbit or ())
    if args.selection_file is not None:
        selected.update(map(int, args.selection_file.read_text().split()))
    records = []
    if args.verify is not None:
        opener = gzip.open if args.verify.suffix == ".gz" else open
        with opener(args.verify, "rt") as stream:
            records = [r for r in map(json.loads, stream) if r["status"] == "unsat"]
        selected = {r["orbit"] for r in records}
    if not selected:
        parser.error("Select one or more orbit indices or supply a proof to replay")
    if args.verify is None and args.target == 41 and args.mode != "complete":
        parser.error("The 41-line search requires --mode complete")
    if args.incidence_symmetry and args.mode != "complete":
        parser.error("--incidence-symmetry requires --mode complete")
    seeds = {i: {} for i in selected}
    for path in args.seed_cuts:
        opener = gzip.open if path.suffix == ".gz" else open
        with opener(path, "rt") as stream:
            for row in map(json.loads, stream):
                if row["orbit"] in selected:
                    for cut in row["cuts"]:
                        key = tuple(sorted(tuple(t) for t in cut["triples"]))
                        seeds[row["orbit"]][key] = cut
    with args.orbits.open() as stream:
        tasks = {i: read_matching(row) for i, row in enumerate(DictReader(stream)) if i in selected}
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        if args.verify is None:
            runs = [pool.submit(test, i, *data, args.timeout, args.seconds, args.models, args.mode,
                                tuple(seeds[i].values()), args.midpoints, args.symmetry, args.target,
                                args.incidence_symmetry)
                    for i, data in tasks.items()]
        else:
            runs = [pool.submit(verify, r, *tasks[r["orbit"]], args.timeout, args.mode) for r in records]
        for future in as_completed(runs):
            print(json.dumps(future.result(), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
