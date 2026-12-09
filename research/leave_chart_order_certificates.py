"""Produce and independently replay inconsistent projection order assumptions."""

import argparse
from collections import defaultdict
import json
from pathlib import Path

from pysat.solvers import Solver

from leave_incidence_sat import initialize, model_table


def generate(catalogue, directory):
    for path in sorted(directory.glob("case-*.jsonl")):
        index = int(path.stem.split("-")[1])
        graph = dict(catalogue[index], sorted_groups=[])
        variables, clauses = initialize(graph, ordered_chart=True)
        triples_by_variable = {v: t for t, v in variables.items()}
        with path.open() as stream, Solver(name="cadical195", bootstrap_with=clauses) as solver:
            if json.loads(next(stream))["graph"] != catalogue[index]:
                raise ValueError(f"The checkpoint does not match chart {index}")
            for number, line in enumerate(stream):
                if number % 149:
                    continue
                triples = [tuple(t) for t in json.loads(line)]
                model_table(triples, variables, graph)
                assumptions = [variables[t] for t in triples]
                solver.conf_budget(15000)
                if solver.solve_limited(assumptions=assumptions) is False:
                    core = sorted(triples_by_variable[v] for v in solver.get_core())
                    yield dict(index=index, model=number, triples=core)


def verify(catalogue, records):
    by_case = defaultdict(dict)
    for record in records:
        index, model = record["index"], record["model"]
        triples = [tuple(t) for t in record["triples"]]
        if not 0 <= index < len(catalogue) or model in by_case[index] or len(set(triples)) != len(triples):
            raise ValueError("Repeated or invalid chart-order certificate")
        by_case[index][model] = triples
    for index, models in sorted(by_case.items()):
        graph = dict(catalogue[index], sorted_groups=[])
        variables, clauses = initialize(graph, ordered_chart=True)
        with Solver(name="glucose42", bootstrap_with=clauses) as solver:
            for triples in models.values():
                if solver.solve(assumptions=[variables[t] for t in triples]):
                    raise ValueError(f"Chart {index} has a consistent order for a purported contradiction")
    return len(by_case), sum(map(len, by_case.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("charts", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--sample", type=Path, help="checkpoints with complete incidence models")
    mode.add_argument("--verify", type=Path, help="stored subsets of triples")
    args = parser.parse_args()
    catalogue = json.loads(args.charts.read_text())["graphs"]
    if args.verify:
        cases, count = verify(catalogue, map(json.loads, args.verify.read_text().splitlines()))
        print(f"Verified {count} order contradictions in {cases} charts")
    else:
        for record in generate(catalogue, args.sample):
            print(json.dumps(record, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
