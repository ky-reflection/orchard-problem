"""Check retained bundled grid orders using determinant signs and incidence theorems."""

import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import combinations, permutations
import json
from math import factorial
from pathlib import Path

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

from grid_direction_symmetry import cells_for
from grid_fixed_projective import fixed_projective_clauses
from grid_rank_chirotope import sign_clauses
from grid_rank_diagonals import diagonal_clauses
from grid_same_neighbor import degree_signatures
from leave_axis_obstructions import axis_clauses


def fixed_order(cycles, rows, columns, singleton=True):
    if sum(cycles) != 9 - singleton or min(cycles) < 2:
        raise ValueError("The cycle support has the wrong number of rows and columns")
    if any(sorted(axis) != list(range(9)) for axis in (rows, columns)):
        raise ValueError("The row and column orders must permute nine ranks")
    cells = cells_for(cycles)
    if singleton:
        cells = (*cells, (8, 8))
    ranks = [{v: i for i, v in enumerate(axis)} for axis in (rows, columns)]
    return tuple(tuple(index[cell[k]] for cell in cells) for k, index in enumerate(ranks))


def equality(clauses, pool, literals, count, condition=None):
    if count > len(literals):
        clauses.append([] if condition is None else [-condition])
        return
    encoded = CardEnc.equals(lits=literals, bound=count, vpool=pool).clauses
    clauses.extend(encoded if condition is None else ([-condition, *c] for c in encoded))


def ordinary_clauses(ordinary, pool, degree):
    clauses = []
    equality(clauses, pool, [ordinary[p, 19] for p in range(17)], degree)
    equality(clauses, pool, [v for (_, b), v in ordinary.items() if b < 17], 14 - degree)
    cap = 5 if degree == 1 else 3
    possible = range(cap + 1)
    flags = {(p, d): pool.id(("degree", p, d)) for p in range(17) for d in possible}
    for p in range(17):
        equality(clauses, pool, [flags[p, d] for d in possible], 1)
        omit = ordinary[p, 19]
        incident = [ordinary[tuple(sorted((p, q)))] for q in range(17) if q != p]
        for d in possible:
            clauses.append([-flags[p, d], -omit if d & 1 else omit])
            equality(clauses, pool, incident, d, flags[p, d])
    for a, b in combinations(range(16), 2):
        clauses.append([-ordinary[a, b], -flags[a, 1], -flags[b, 1]])
    if degree == 1:
        clauses.extend([-ordinary[p, 19], -flags[p, 0]] for p in range(16))
    signatures = [entry for entry in degree_signatures() if entry[0] == degree]
    choices = [pool.id(("profile", signature)) for signature in signatures]
    equality(clauses, pool, choices, 1)
    for (_, hub, two, four, three, five), choice in zip(signatures, choices):
        clauses.append([-choice, flags[16, hub]])
        for d, count in ((2, two), (4, four), (3, three), (5, five)):
            equality(clauses, pool, [flags[p, d] for p in range(17) if d in possible], count, choice)
    return clauses


def bundled_ordinary_clauses(ordinary, pool, degree, target, finite):
    clauses = []
    third = finite + 2
    equality(clauses, pool, [ordinary[p, third] for p in range(finite)], degree)
    equality(clauses, pool, [v for (_, b), v in ordinary.items() if b < finite], 210 - 3 * target - degree)
    cap = degree if target == 66 else 4
    for p in range(finite):
        flags = [pool.id(("degree", p, d)) for d in range(cap + 1)]
        equality(clauses, pool, flags, 1)
        omit = ordinary[p, third]
        incident = [ordinary[tuple(sorted((p, q)))] for q in range(finite) if q != p]
        for d, flag in enumerate(flags):
            clauses.append([-flag, omit if d & 1 else -omit])
            equality(clauses, pool, incident, d, flag)
    return clauses


def projected_order_clauses(x, y, slope, variables, pool):
    clauses = []
    finite = len(x)
    order = {(a, b): pool.id(("compare", a, b)) for a, b in permutations(range(finite), 2)}
    for a, b in combinations(range(finite), 2):
        ab, ba = order[a, b], order[b, a]
        equality_tie = variables.get((a, b, finite + 2))
        clauses.append([ab, ba])
        if equality_tie is None:
            clauses.append([-ab, -ba])
        else:
            clauses.extend(([-ab, -ba, equality_tie], [-equality_tie, ab], [-equality_tie, ba]))
        dx, dy = x[b] - x[a], slope * (y[b] - y[a])
        if dx >= 0 and dy <= 0:
            clauses.append([ab])
        if dx <= 0 and dy >= 0:
            clauses.append([ba])
    for a, b, c in permutations(range(finite), 3):
        clauses.append([-order[a, b], -order[b, c], order[a, c]])
    for triple, v in variables.items():
        if max(triple) < finite:
            a, b, c = sorted(triple, key=x.__getitem__)
            ab, bc = order[a, b], order[b, c]
            clauses.extend(([-v, -ab, bc], [-v, ab, -bc]))
    return clauses, order


def build(cycles, rows, columns, degree, slope, sign_width=3, all_fixed_pappus=False, target=58):
    degrees = {58: (1, 3), 65: (2, 4), 66: (2, 4)}
    if degree not in degrees.get(target, ()) or slope not in (-1, 1):
        raise ValueError("Unsupported target, ordinary degree, or sign of the slope")
    x, y = fixed_order(cycles, rows, columns, singleton=target == 58)
    size = len(x)
    infinity = (size, size + 1, size + 2)
    pool = IDPool()
    fixed = [infinity]
    for axis, ranks in zip(infinity, (x, y)):
        fixed.extend((a, b, axis) for a, b in combinations(range(size), 2) if ranks[a] == ranks[b])
    ties = [(a, b, infinity[-1]) for a, b in combinations(range(size), 2)
            if (x[a] - x[b]) * (y[a] - y[b]) * slope > 0]
    finite = []
    for triple in combinations(range(size), 3):
        a, b, c = sorted(triple, key=x.__getitem__)
        if x[a] < x[b] < x[c] and (y[a] < y[b] < y[c] or y[a] > y[b] > y[c]):
            finite.append(triple)
    variables = {t: pool.id(("triple", t)) for t in (*fixed, *ties, *finite)}
    cover = defaultdict(list)
    for triple, literal in variables.items():
        for pair in combinations(triple, 2):
            cover[pair].append(literal)
    ordinary = {pair: pool.id(("ordinary", pair)) for pair in combinations(range(size + 3), 2)}
    clauses = [[variables[t]] for t in fixed]
    for pair, literal in ordinary.items():
        choices = [*cover[pair], literal]
        clauses.append(choices)
        clauses.extend([-a, -b] for a, b in combinations(choices, 2))
    if target == 58:
        clauses.extend(ordinary_clauses(ordinary, pool, degree))
    else:
        clauses.extend(bundled_ordinary_clauses(ordinary, pool, degree, target, size))
    projected, comparisons = projected_order_clauses(x, y, slope, variables, pool)
    clauses.extend(projected)
    for axis in infinity[:2]:
        pencil = (axis, *sorted(set(infinity) - {axis}))
        local, _ = axis_clauses(dict(vertices=size + 3, infinity_triple=pencil), variables,
                                [t for t in fixed if t != infinity and axis in t])
        clauses.extend(local)
    clauses.extend(fixed_projective_clauses(variables, set(fixed), infinity, all_fixed_pappus))
    clauses.extend(diagonal_clauses(x, y, {(a, b): variables[a, b, w] for a, b, w in ties}))
    clauses.extend(sign_clauses(x, y, slope, variables, comparisons, pool, max_unknown=sign_width))
    return pool.top, clauses, variables


def solve_case(task, target=58):
    cycles, rows, columns, degree, slope, order, solvers, conflicts, dimacs, sign_width, all_fixed_pappus = task
    nvars, clauses, variables = build(cycles, rows, columns, degree, slope, sign_width, all_fixed_pappus, target)
    header = f"p cnf {nvars} {len(clauses)}\n"
    digest = sha256(header.encode())
    prefix = "" if target == 58 else f"{target}-"
    cnf_path = None if dimacs is None else dimacs / f"{prefix}order-{order}-d{degree}-sign{slope}.cnf"
    if cnf_path is None:
        for clause in clauses:
            digest.update((" ".join(map(str, (*clause, 0))) + "\n").encode())
    else:
        with cnf_path.open("w", newline="\n") as stream:
            stream.write(header)
            for clause in clauses:
                line = " ".join(map(str, (*clause, 0))) + "\n"
                stream.write(line)
                digest.update(line.encode())
    checks = {}
    witness = None
    for name in solvers:
        with Solver(name=name, bootstrap_with=clauses) as solver:
            if conflicts:
                solver.conf_budget(conflicts)
                verdict = solver.solve_limited()
            else:
                verdict = solver.solve()
            checks[name] = "excluded" if verdict is False else "possible" if verdict is True else "budget"
            if verdict is True and witness is None:
                model = set(solver.get_model())
                witness = sorted(triple for triple, v in variables.items() if v in model)
    record = dict(order=order, support="+".join(map(str, cycles)), degree=degree, slope=slope, rows=rows,
                  columns=columns, sign_width=sign_width, all_fixed_pappus=all_fixed_pappus,
                  variables=nvars, clauses=len(clauses),
                  sha256=digest.hexdigest(), checks=checks)
    if witness is not None:
        record["abstract_triples"] = witness
    if target != 58:
        record["target"] = target
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("audit", type=Path, nargs="+")
    parser.add_argument("--order", type=int, action="append")
    parser.add_argument("--solver", action="append")
    parser.add_argument("--conflicts", type=int, default=250000)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--dimacs", type=Path, help="write CNF input for independent proof generation")
    parser.add_argument("--sign-width", type=int, choices=(3, 4, 5), default=3,
                        help="maximum number of unknown signs in a relation")
    parser.add_argument("--all-fixed-pappus", action="store_true", help="compile Pappus at every fixed line")
    args = parser.parse_args()
    if args.dimacs is not None:
        args.dimacs.mkdir(parents=True, exist_ok=True)
    solvers = args.solver or ["cadical195"]
    tasks = []
    targets = []
    for file in args.audit:
        audit = json.loads(file.read_text())
        target = audit["target"]
        if target not in (58, 65, 66):
            raise ValueError("The audit must cover a bundled 58-, 65-, or 66-line chart")
        degree = audit["singleton_degree" if target == 58 else "bundled_degree"]
        cycles = tuple(map(int, audit["support"].split("+")))
        for record in audit["certificates"]:
            order = record["order"]
            if record["status"] != "excluded" and (args.order is None or order in args.order):
                if not 0 <= order < audit["total_rows"] * (factorial(9) // 2):
                    raise ValueError("The retained order falls outside the support")
                tasks.extend((cycles, record["rows"], record["columns"], degree, slope, order,
                              solvers, args.conflicts, args.dimacs, args.sign_width,
                              args.all_fixed_pappus) for slope in (-1, 1))
                targets.extend((target, target))
    if not tasks:
        parser.error("No retained order matches this request")
    with ProcessPoolExecutor(args.jobs) as workers:
        for result in workers.map(solve_case, tasks, targets):
            print(json.dumps(result, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
