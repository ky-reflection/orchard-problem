"""Obtain verified incidence cores from ordered affine sign constraints."""

import argparse
from collections import Counter, defaultdict
from contextlib import ExitStack
from hashlib import sha256
import json
from pathlib import Path
from time import monotonic

from pysat.solvers import Solver

from grid_affine_signs import affine_chart_formula
from leave_incidence_sat import model_table


def ordinary_chart(graph):
    return {"vertices": graph["vertices"], "edges": [list(edge) for edge in graph["edges"]],
            "infinity_triple": list(graph["infinity_triple"])}


def transport_seed_cores(cores, graph, fixed):
    """Align each core's fixed-pencil incidences by permuting ordinary twins."""
    axis = graph.get("fixed_axis", graph["infinity_triple"][0])
    infinity = frozenset(graph["infinity_triple"])
    pairs = {tuple(p for p in triple if p != axis) for triple in fixed}
    if not pairs:
        raise ValueError("Affine core transport requires a fixed pencil matching")
    neighbors = [set() for _ in range(graph["vertices"])]
    for a, b in graph["edges"]:
        neighbors[a].add(b)
        neighbors[b].add(a)
    groups = defaultdict(list)
    colors = {}
    for p in sorted({p for pair in pairs for p in pair}):
        color = tuple(sorted(neighbors[p]))
        groups[color].append(p)
        colors[p] = color

    def buckets(selected):
        result = defaultdict(list)
        for pair in sorted(selected):
            a, b = sorted(pair, key=lambda p: (colors[p], p))
            result[colors[a], colors[b]].append((a, b))
        return result

    targets = buckets(pairs)
    surviving = set()
    moved = 0
    for row in cores:
        core = tuple(map(tuple, row))
        requested = {tuple(p for p in t if p != axis) for t in core if axis in t and frozenset(t) != infinity}
        if requested <= pairs:
            surviving.add(core)
            continue
        points = {p for pair in requested for p in pair}
        if len(points) != 2 * len(requested) or not points <= colors.keys():
            continue
        sources = buckets(requested)
        if any(len(group) > len(targets[kind]) for kind, group in sources.items()):
            continue
        mapping = {}
        for kind, group in sources.items():
            for source, target in zip(group, targets[kind]):
                mapping.update(zip(source, target))
        used = set(mapping.values())
        for group in groups.values():
            mapping.update(zip((p for p in group if p not in mapping), (p for p in group if p not in used)))
        surviving.add(tuple(sorted(tuple(sorted(mapping.get(p, p) for p in triple)) for triple in core)))
        moved += 1
    return sorted(surviving), moved


class AffineRefutations:
    def __init__(self, graph, conflicts):
        self.graph = ordinary_chart(graph)
        self.variables, self.clauses = affine_chart_formula(self.graph)
        self.reverse = {lit: triple for triple, lit in self.variables.items()}
        self.conflicts = conflicts
        self.generator = Solver(name="cadical195", bootstrap_with=self.clauses)
        self.verifier = Solver(name="glucose42", bootstrap_with=self.clauses)
        self.verified = set()

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.generator.delete()
        self.verifier.delete()

    def check(self, triples):
        self.generator.conf_budget(self.conflicts)
        status = self.generator.solve_limited(assumptions=[self.variables[t] for t in triples])
        if status is not False:
            return ("compatible" if status else "search_budget"), None
        core = tuple(sorted(self.generator.get_core() or ()))
        if not self.verify(core):
            return "verification_budget", None
        return "excluded", tuple(self.reverse[lit] for lit in core)

    def verify(self, core):
        core = tuple(sorted(core))
        if core in self.verified:
            return True
        self.verifier.conf_budget(self.conflicts)
        result = self.verifier.solve_limited(assumptions=core)
        if result is True:
            raise ValueError("The independent solver found an extension of a purported affine incidence core")
        if result is None:
            return False
        self.verified.add(core)
        return True

    def shorten(self, core, deadline):
        original = tuple(sorted(core))
        remaining = original
        for lit in original:
            if monotonic() >= deadline:
                break
            if lit not in remaining:
                continue
            trial = [item for item in remaining if item != lit]
            self.generator.conf_budget(self.conflicts)
            if self.generator.solve_limited(assumptions=trial) is False:
                remaining = tuple(sorted(self.generator.get_core() or ()))
        if remaining != original and self.verify(remaining):
            return remaining
        return original


class LearnedAffineCuts:
    def __init__(self, graph, variables, seed_payload, model_path, fixed=()):
        self.graph = graph
        self.fixed = fixed
        self.variables = variables
        self.report = json.loads(seed_payload)
        self.model_path = model_path
        self.outcomes = Counter()
        self.learned = {}
        self.journal = None
        self.seeds = []
        self.stack = ExitStack()

    def __enter__(self):
        if self.report["graph"] != ordinary_chart(self.graph):
            raise ValueError("Affine cores use a different ordinary graph or infinity triple")
        with ExitStack() as stack:
            self.oracle = stack.enter_context(AffineRefutations(self.graph, 10000))
            if self.oracle.variables != self.variables:
                raise ValueError("Affine and incidence triple identifiers differ")
            records = self.report["cores"]
            if self.fixed:
                records, moved = transport_seed_cores(records, self.graph, self.fixed)
                self.outcomes["transported"] = moved
            for record in records:
                core = tuple(self.variables[tuple(t)] for t in record)
                if self.oracle.verify(core):
                    self.seeds.append(tuple(-lit for lit in core))
                    self.outcomes["seeded"] += 1
            if self.model_path is not None:
                directory = self.model_path.parent / "affine-cores"
                directory.mkdir(exist_ok=True)
                self.journal = stack.enter_context((directory / self.model_path.name).open("a+b"))
                self.journal.seek(0)
                data = self.journal.read()
                complete = data.rfind(b"\n") + 1
                if complete != len(data):
                    self.journal.truncate(complete)
                for line in data[:complete].splitlines():
                    row = json.loads(line)
                    self.learned[row["model_sha256"]] = tuple(map(tuple, row["core"]))
            self.stack = stack.pop_all()
        return self

    def __exit__(self, *_):
        self.stack.close()

    def clause(self, triples, new):
        model = sha256(json.dumps(triples, separators=(",", ":")).encode()).hexdigest()
        core = self.learned.get(model)
        if core is not None:
            if not set(core) <= set(triples) or not self.oracle.verify([self.variables[t] for t in core]):
                raise ValueError("A recorded affine core did not replay for its incidence model")
        elif new:
            answer, core = self.oracle.check(triples)
            self.outcomes[answer] += 1
            if core is not None:
                self.learned[model] = core
                if self.journal is not None:
                    record = dict(model_sha256=model, core=core)
                    self.journal.write((json.dumps(record, separators=(",", ":")) + "\n").encode())
                    self.journal.flush()
        return tuple(-self.variables[t] for t in core) if core is not None else None


def find_refutations(history, limit, conflicts):
    with history.open(encoding="utf-8") as stream:
        source = json.loads(next(stream))["graph"]
        graph = ordinary_chart(source)
        results = Counter()
        cores = set()
        with AffineRefutations(graph, conflicts) as oracle:
            for index, line in enumerate(stream):
                if index >= limit or not line.endswith("\n"):
                    break
                triples = tuple(map(tuple, json.loads(line)))
                model_table(triples, oracle.variables, graph)
                answer, core = oracle.check(triples)
                if core is not None:
                    cores.add(core)
                results[answer] += 1
    return {"graph": graph, "outcomes": dict(results), "cores": sorted(cores)}


def verify_core_report(report):
    seen = set()
    with AffineRefutations(report["graph"], 10000) as oracle:
        for row in report["cores"]:
            core = tuple(sorted(oracle.variables[tuple(triple)] for triple in row))
            if len(core) != len(set(core)) or core in seen or not oracle.verify(core):
                raise ValueError("An affine core is repeated or did not verify")
            seen.add(core)
    return len(seen)


def minimize_core_report(report, seconds):
    deadline = monotonic() + seconds
    outcomes = Counter()
    result = set()
    with AffineRefutations(report["graph"], 1000) as oracle:
        for row in report["cores"]:
            core = tuple(sorted(oracle.variables[tuple(triple)] for triple in row))
            if monotonic() < deadline:
                shortened = oracle.shorten(core, deadline)
                outcomes["processed"] += 1
            else:
                shortened = core
            outcomes["shortened"] += len(shortened) < len(core)
            outcomes["removed_literals"] += len(core) - len(shortened)
            result.add(shortened)
    revised = dict(report, minimization=dict(outcomes), cores=[[oracle.reverse[lit] for lit in core] for core in sorted(result)])
    verify_core_report(revised)
    return revised


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="replay the incidence cores in this JSON report")
    parser.add_argument("--minimize", type=Path, help="write a report with shorter independently verified cores")
    parser.add_argument("--seconds", type=int, default=120, help="time budget for deletion checks")
    args = parser.parse_args()
    report = json.loads(args.report.read_bytes())
    if args.minimize:
        if args.seconds < 1:
            parser.error("The deletion budget must be positive")
        revised = minimize_core_report(report, args.seconds)
        temporary = args.minimize.with_suffix(".pending.json")
        temporary.write_text(json.dumps(revised, separators=(",", ":")) + "\n", encoding="utf-8")
        temporary.replace(args.minimize)
        print(f"Rechecked {len(revised['cores'])} cores after minimization: {revised['minimization']}")
        return
    count = verify_core_report(report)
    print(f"Verified {count} affine incidence cores")


if __name__ == "__main__":
    main()
