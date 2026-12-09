"""Verify equal-distance contradictions using just the triples in each cut."""

import argparse
from itertools import combinations
import json
from pathlib import Path

from grid_exact_span import span_witness
from grid_log_distances import difference
from leave_log_sat import relations


def equations(infinity, required):
    finite = sorted(set(range(20)) - set(infinity))
    variables = {t: i for i, t in enumerate(sorted(required), 1)}
    return [dict(row) for _, row in relations(infinity, finite, variables)]


def premise_data(record):
    infinity = tuple(record["infinity"])
    required = [tuple(t) for t in record["required"]]
    forbidden = {tuple(t) for t in record["absent"]}
    pairs = [tuple(edge) for edge in record["pairs"]]
    axis = record["axis"]
    if not 0 <= axis < 3 or infinity not in required or forbidden.intersection(required):
        raise ValueError("Invalid line at infinity or inconsistent triple requirements")
    if any(len(t) != 3 or not 0 <= t[0] < t[1] < t[2] < 20 for t in [*required, *forbidden]):
        raise ValueError("Invalid triple labels")
    covered = {p for t in required for p in combinations(t, 2)}
    if len(covered) != 3 * len(required):
        raise ValueError("A required point pair occurs on two lines")
    if len(pairs) != 3 or len(set(pairs)) != 3 or any(len(p) != 2 or not 0 <= p[0] < p[1] < 20 for p in pairs):
        raise ValueError("The witness needs three distinct finite point pairs")
    points = set.union(*(set(pair) for pair in pairs))
    common = set.intersection(*(set(pair) for pair in pairs))
    if points.intersection(infinity) or not (len(points) == 3 or (len(points) == 4 and len(common) == 1)):
        raise ValueError("The distance shape cannot give the indicated contradiction")
    for a, b in combinations(sorted(points), 2):
        tie = tuple(sorted((a, b, infinity[axis])))
        if tie in required or (tie not in forbidden and covered.isdisjoint(combinations(tie, 2))):
            raise ValueError("The output points need distinct projected ranks")
    return equations(infinity, required), [(axis, pair) for pair in pairs]


def certify(record):
    rows, distances = premise_data(record)
    identities = []
    for distance in distances[1:]:
        found = span_witness(rows, [{distances[0]: 1, distance: -1}])
        if found is None:
            raise ArithmeticError("The stated premises alone cannot force equal distances")
        _, scale, terms = found
        identities.append(dict(scale=scale, terms=terms))
    return dict(record, identities=identities)


def verify(record):
    rows, distances = premise_data(record)
    if len(record["identities"]) != 2:
        raise ValueError("The witness needs two identities")
    for distance, identity in zip(distances[1:], record["identities"]):
        scale = identity["scale"]
        if type(scale) is not int or scale <= 0:
            raise ValueError("The identity scale must be positive")
        terms = []
        for i, weight in identity["terms"]:
            if type(i) is not int or not 0 <= i < len(rows) or type(weight) is not int:
                raise ValueError("Invalid source row or coefficient")
            terms.extend((key, coefficient * weight) for key, coefficient in rows[i].items())
        if difference(*terms) != {distances[0]: scale, distance: -scale}:
            raise ValueError("The partial equations do not imply the claimed equality")


def compare_completions(records, full, charts):
    from pysat.solvers import Solver

    from leave_incidence_sat import initialize

    limit = 64
    for record in records:
        case, model = record["case"], record["model"]
        before = full[case, model]
        variables, clauses = initialize(charts[case])
        labels = set(variables.values())
        triples = [tuple(t) for t in before["triples"]]
        infinity = set(before["infinity"])
        finite = [t for t in triples if infinity.isdisjoint(t)]
        used = {i // 4 for proof in before["certificate"]["identities"] for i, weight in proof["terms"]
                if weight and i < 4 * len(finite)}
        long = [t for t in triples if not infinity.isdisjoint(t)] + [finite[i] for i in used]

        def count(required, absent):
            assumptions = [variables[tuple(t)] for t in required]
            assumptions.extend(-variables[tuple(t)] for t in absent if tuple(t) in variables)
            with Solver(name="glucose42", bootstrap_with=clauses) as solver:
                for number in range(limit):
                    if not solver.solve(assumptions=assumptions):
                        return number
                    solver.add_clause([-v for v in solver.get_model() if v > 0 and v in labels])
            return limit

        yield dict(case=case, model=model, cap=limit, full=count(long, []),
                   short=count(record["required"], record["absent"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--compare-full", type=Path, help="also count abstract completions for the prior certificates")
    parser.add_argument("--charts", type=Path, help="the ordinary graphs used for the completion comparison")
    args = parser.parse_args()
    if (args.compare_full is None) != (args.charts is None):
        parser.error("The completion comparison requires both --compare-full and --charts")
    records = list(map(json.loads, args.archive.read_text().splitlines()))
    for record in records:
        verify(record)
    if args.compare_full is None:
        print(f"Verified {len(records)} contradictions from their stated positive and negative premises")
    else:
        full = {(r["case"], r["model"]): r for r in map(json.loads, args.compare_full.read_text().splitlines())}
        charts = json.loads(args.charts.read_text())["graphs"]
        for result in compare_completions(records, full, charts):
            print(json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
