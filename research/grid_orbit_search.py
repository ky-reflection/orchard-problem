"""Search the surviving six- or seven-diagonal grid classes by saturated pivots."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from csv import DictReader
from io import StringIO
from itertools import combinations, permutations
import json
from pathlib import Path
import signal
import subprocess

from grid_direction_symmetry import axis_matchings, read_matching
from grid_global import Deadline, determinants, examine, interrupt, pivot_matchings, prepare_projection
from grid_real import cells_for, project


def automorphisms(directions):
    """Enumerate vertex permutations allowed to permute the three directions."""
    size = len(directions[0])
    for colors in permutations(range(3)):
        def extend(image):
            seed = next((u for u, v in enumerate(image) if v < 0), None)
            if seed is None:
                yield tuple(image)
                return
            for target in sorted(set(range(size)) - set(image)):
                candidate = list(image)
                used = set(image)
                pending = [(seed, target)]
                for u, v in pending:
                    if candidate[u] >= 0:
                        if candidate[u] != v:
                            break
                    elif v in used:
                        break
                    else:
                        candidate[u] = v
                        used.add(v)
                        successors = [(directions[i][u], directions[j][v]) for i, j in enumerate(colors)]
                        if any((a < 0) != (b < 0) for a, b in successors):
                            break
                        pending.extend((a, b) for a, b in successors if a >= 0)
                else:
                    yield from extend(candidate)

        yield from extend([-1] * size)


def representatives(cycles, mates):
    group = tuple(automorphisms((*axis_matchings(cycles), mates)))
    unseen = set(range(14))
    while unseen:
        pivot = min(unseen)
        points = {g[pivot] for g in group}
        unseen.difference_update(points)
        yield pivot, tuple(sorted(points))


def cover(tasks):
    # At least four finite points must be saturated. Excluding any eleven
    # is sufficient, so minimize the number of local pairings in that cover.
    costs = {0: (0, ())}
    for index, task in enumerate(tasks):
        size = len(task["points"])
        for covered, (cost, chosen) in list(costs.items()):
            key = covered + size
            candidate = cost + task["branches"], chosen + (index,)
            if key not in costs or candidate < costs[key]:
                costs[key] = candidate
    _, selected = min(cost for covered, cost in costs.items() if covered >= 11)
    return [tasks[i] for i in selected]


def cover_six(tasks, cells):
    """Leave only cells covered by four row or column labels."""
    candidates = [
        (task, tuple((cells[p][0], 7 + cells[p][1]) for p in task["points"]))
        for task in tasks
    ]
    costs = []
    for labels in combinations(range(14), 4):
        labels = set(labels)
        selected = tuple(i for i, (_, pairs) in enumerate(candidates)
                         if any(a not in labels and b not in labels for a, b in pairs))
        costs.append((sum(tasks[i]["branches"] for i in selected), selected))
    _, best = min(costs)
    return [tasks[i] for i in best]


def tasks_for(path, selected, every_pivot, free_variables=None, target=42):
    with path.open() as stream:
        for orbit, row in enumerate(DictReader(stream)):
            if row.get(f"eligible_{target}", "1" if target == 41 else "0") != "1" or (selected and orbit not in selected):
                continue
            cycles, mates = read_matching(row)
            cells = cells_for(cycles)
            singles = mates.count(-1)
            if free_variables is not None:
                pivot = next(p for p, mate in enumerate(mates) if mate >= 0)
                projected = project(cells, pivot, mates)
                variables = set().union(*(v.free_symbols for point in projected[0] for v in point))
                if len(variables) != free_variables:
                    continue
            tasks = [
                dict(orbit=orbit, cycles=cycles, mates=mates, singles=singles, pivot=pivot,
                     points=points, branches=sum(1 for _ in pivot_matchings(cells, pivot, mates)))
                for pivot, points in representatives(cycles, mates) if mates[pivot] >= 0
            ]
            if every_pivot or target == 41:
                yield from tasks
            elif singles:
                yield from cover_six(tasks, cells)
            else:
                yield from cover(tasks)


def input_line(task):
    cycles = task["cycles"]
    return " ".join(map(str, (task["orbit"], task["pivot"], len(cycles), *cycles, *task["mates"])))


def incidence_filter(executable, tasks):
    text = "".join(f"{input_line(task)}\n" for task in tasks)
    process = subprocess.run([str(executable), "--branches"], input=text, text=True,
                             capture_output=True, check=True)
    result = { (task["orbit"], task["pivot"]): {} for task in tasks }
    for row in DictReader(StringIO(process.stdout)):
        key = int(row["orbit"]), int(row["pivot"])
        triples = tuple(tuple(sorted(map(int, t.split("-"))))
                        for t in row["added"].split("|") if t)
        result[key][int(row["branch"])] = row["status"], triples
    for task in tasks:
        if len(result[task["orbit"], task["pivot"]]) != task["branches"]:
            raise ValueError("Incomplete incidence filter")
    return result


def excluded(record, target=42):
    if record.get("strict_upper_threshold", target + 1) <= target:
        return True
    return record["complete"] and (record["max_three_point_lines"] or 0) < target


def analyze_pivot(task, directory, timeout, incidences, linear_order=False, target=42):
    orbit, pivot = task["orbit"], task["pivot"]
    path = directory / f"{orbit}-{pivot}.jsonl"
    records = {}
    if path.exists():
        records = {row["branch"]: row for line in path.read_text().splitlines()
                   if excluded(row := json.loads(line), target)}
    cells = cells_for(task["cycles"])
    projected = project(cells, pivot, task["mates"])
    triples = determinants(projected[0])
    prepared = prepare_projection(projected)
    order_check = None
    if linear_order:
        from grid_six_linear_order import LinearOrderCheck
        order_check = LinearOrderCheck(task["cycles"], task["mates"], 60)
    signal.signal(signal.SIGALRM, interrupt)
    for branch, matching in enumerate(pivot_matchings(cells, pivot, task["mates"])):
        if branch in records:
            if tuple(map(tuple, records[branch]["matching"])) != matching:
                raise ValueError("The saved branch does not match its current enumeration")
            continue
        status, implied = incidences.get(branch, ("open", ()))
        if status != "open":
            result = {"branch": branch, "matching": matching, "complete": False,
                      "strict_upper_threshold": 41, "incidence": status}
        else:
            if order_check is not None:
                required = [tuple(sorted((pivot, a, b))) for a, b in matching]
                required.extend(t for t in implied if t in triples)
                core = order_check.core(required)
                if core is not None:
                    records[branch] = {"branch": branch, "matching": matching, "complete": False,
                                       "strict_upper_threshold": 41, "linear_order_core": core}
                    continue
            try:
                signal.setitimer(signal.ITIMER_REAL, timeout)
                result = examine(task, -1, branch, matching, projected, triples,
                                 None, target, False, prepared, implied)
                result.pop("case")
            except Deadline:
                result = {"branch": branch, "matching": matching, "complete": False, "timeout": True}
            finally:
                signal.setitimer(signal.ITIMER_REAL, 0)
        records[branch] = result
    staging = path.with_suffix(".tmp")
    staging.write_text("".join(json.dumps(records[i], sort_keys=True) + "\n" for i in sorted(records)))
    staging.replace(path)
    if len(records) != task["branches"]:
        raise ValueError("The branch enumeration did not finish")
    exact = [r for r in records.values() if r["complete"]]
    unresolved = [r["branch"] for r in records.values() if not excluded(r, target)]
    return task | {
        "unresolved": sorted(unresolved),
        "incidence": dict(Counter(r["incidence"] for r in records.values() if "incidence" in r)),
        "exact": len(exact),
        "max_exact": max((r["max_three_point_lines"] for r in exact if r["max_three_point_lines"] is not None),
                         default=None),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("orbits", type=Path)
    parser.add_argument("--orbit", type=int, action="append", help="zero-based row in the orbit table")
    parser.add_argument("--all-pivots", action="store_true")
    parser.add_argument("--target", type=int, choices=(41, 42), default=42)
    parser.add_argument("--free-variables", type=int, help="only search classes of this affine dimension")
    parser.add_argument("--incidence-input", action="store_true", help="only print input for grid_incidence.cpp")
    parser.add_argument("--incidence", type=Path, help="path to the compiled grid_incidence executable")
    parser.add_argument("--linear-order", action="store_true", help="apply exact linear order checks before algebra")
    parser.add_argument("--directory", type=Path, help="branch results and resumable work")
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--timeout", type=float, default=2, help="seconds per unfinished branch")
    args = parser.parse_args()
    tasks = list(tasks_for(args.orbits, set(args.orbit or ()), args.all_pivots, args.free_variables, args.target))
    if args.incidence_input:
        for task in tasks:
            print(input_line(task))
        return
    if args.directory is None:
        parser.error("--directory is required for the algebraic search")
    args.directory.mkdir(parents=True, exist_ok=True)
    incidences = {} if args.incidence is None else incidence_filter(args.incidence.resolve(), tasks)
    summary = []
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        futures = [
            pool.submit(analyze_pivot, task, args.directory, args.timeout,
                        incidences.get((task["orbit"], task["pivot"]), {}), args.linear_order, args.target)
            for task in tasks
        ]
        for future in as_completed(futures):
            result = future.result()
            summary.append(result)
            print(json.dumps(result, sort_keys=True), flush=True)
    summary.sort(key=lambda task: (task["orbit"], task["pivot"]))
    (args.directory / "summary.jsonl").write_text(
        "".join(json.dumps(result, sort_keys=True) + "\n" for result in summary)
    )


if __name__ == "__main__":
    main()
