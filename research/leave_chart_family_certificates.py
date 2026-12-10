"""Verify an exhaustive subfamily of three-leaf charts for each unpaired ordinary graph."""

import argparse
from itertools import combinations
import json
from pathlib import Path

from igraph import Graph

from leave20_noleaf import CASES, leaf_charts, make_graph
from leave_incidence_sat import leaf_chart_bound
from leave_leaf_certificates import allowed_pairs_and_triples, find_certificate, weighted_pair_bound


def chart_orbits(graph):
    def signature(triple):
        colors = [int(i in triple) for i in range(20)]
        ordinary.vs["marked"] = colors
        canon = ordinary.permute_vertices(ordinary.canonical_permutation(color=colors))
        return tuple(canon.vs["marked"]), tuple(sorted(tuple(sorted(e)) for e in canon.get_edgelist()))

    ordinary = Graph(n=20, edges=graph["edges"])
    charts = list(leaf_charts(graph))
    representative = {signature(chart["infinity_triple"]): i for i, chart in enumerate(charts)}
    if len(representative) != len(charts):
        raise ValueError("The chart list has two representatives of the same orbit")
    eligible, _ = leaf_chart_bound(graph)
    return {t: representative[signature(t)] for t in eligible}, len(charts)


def verify(graph, record):
    orbits, count = chart_orbits(graph)
    chosen = set(record["chosen"])
    if not chosen or not chosen <= set(range(count)) or len(chosen) != len(record["chosen"]):
        raise ValueError("Missing, invalid or repeated chart choice")
    included = {t for t, j in orbits.items() if j in chosen}
    lower = weighted_pair_bound(graph, record, included)
    if lower != record["lower"] or lower <= 0:
        raise ValueError("The selected chart family is not certified to occur")
    return count


def generate(graphs):
    for i, graph in enumerate(graphs):
        orbits, count = chart_orbits(graph)
        for size in range(1, count + 1):
            proofs = []
            for chosen in combinations(range(count), size):
                eligible = {t for t, j in orbits.items() if j in chosen}
                proof = find_certificate(graph, eligible)
                if proof["lower"] > 0:
                    proofs.append(dict(proof, index=i, chosen=chosen))
            if proofs:
                best = max(proofs, key=lambda record: record["lower"])
                verify(graph, best)
                yield best
                break
        else:
            raise ArithmeticError("The full chart family has no positive lower bound")


def matching_cost_catalogues(graphs, costs):
    catalogues = [chart_orbits(graph) for graph in graphs]
    if len(costs) != sum(count for _, count in catalogues) or any(type(cost) is not int or cost < 1 for cost in costs):
        raise ValueError("Supply one positive matching cost per catalogue chart")
    return catalogues


def generate_by_cost(graphs, costs):
    catalogues = matching_cost_catalogues(graphs, costs)
    offset = 0
    for index, (graph, (orbits, count)) in enumerate(zip(graphs, catalogues)):
        candidates = []
        for size in range(1, count + 1):
            for chosen in combinations(range(count), size):
                candidates.append((sum(costs[offset + j] for j in chosen), chosen))
        for _, chosen in sorted(candidates, key=lambda item: (item[0], len(item[1]), item[1])):
            selected = set(chosen)
            included = {t for t, j in orbits.items() if j in selected}
            proof = find_certificate(graph, included)
            if proof["lower"] > 0:
                record = dict(proof, index=index, chosen=chosen)
                verify(graph, record)
                yield record
                break
        else:
            raise ArithmeticError("The full chart family has no positive lower bound")
        offset += count


def verify_incidence_cover(triples, nonordinary):
    triangles = [tuple(t) for t in triples]
    if len(triangles) != 58 or any(len(t) != 3 or not 0 <= t[0] < t[1] < t[2] < 20 for t in triangles):
        raise ValueError("A witness must contain 58 triples on the twenty points")
    pairs = [p for t in triangles for p in combinations(t, 2)]
    if len(pairs) != len(set(pairs)) or set(pairs) != nonordinary:
        raise ValueError("A witness must cover every nonordinary pair exactly once")
    return triangles


def verify_cost_minimality(graphs, records, costs, witnesses):
    catalogues = matching_cost_catalogues(graphs, costs)
    if len(records) != len(graphs):
        raise ValueError("Matching cost records must cover every ordinary graph")
    avoided = [[] for _ in graphs]
    nonordinary = [set(allowed_pairs_and_triples(graph)[0]) for graph in graphs]
    for witness in witnesses:
        index = witness["index"]
        if type(index) is not int or not 0 <= index < len(graphs):
            raise ValueError("The witness names an unknown ordinary graph")
        orbits, count = catalogues[index]
        triangles = verify_incidence_cover(witness["triples"], nonordinary[index])
        used = {orbits[t] for t in triangles if t in orbits}
        avoided[index].append(set(range(count)) - used)
    offset = 0
    checked = 0
    for index, ((_, count), record) in enumerate(zip(catalogues, records)):
        if record["index"] != index:
            raise ValueError("Matching cost records must be ordered by ordinary graph")
        local = costs[offset:offset + count]
        incumbent = sum(local[j] for j in record["chosen"])
        for size in range(count + 1):
            for chosen in combinations(range(count), size):
                if sum(local[j] for j in chosen) < incumbent:
                    if not any(set(chosen) <= absent for absent in avoided[index]):
                        raise ValueError(f"Graph {index} has a cheaper family without an avoidance witness: {chosen}")
                    checked += 1
        offset += count
    return checked


def verify_minimality(graphs, records, witnesses):
    expected = set()
    orbits = []
    nonordinary = []
    for i, (graph, record) in enumerate(zip(graphs, records)):
        labels, count = chart_orbits(graph)
        orbits.append(labels)
        nonordinary.append(set(allowed_pairs_and_triples(graph)[0]))
        expected.update((i, excluded) for excluded in combinations(range(count), len(record["chosen"]) - 1))
    seen = set()
    for witness in witnesses:
        i = witness["index"]
        excluded = tuple(witness["excluded"])
        key = (i, excluded)
        if key in seen or key not in expected:
            raise ValueError("Unexpected or repeated avoided chart family")
        triangles = verify_incidence_cover(witness["triples"], nonordinary[i])
        if any(orbits[i].get(triple) in excluded for triple in triangles):
            raise ValueError("A witness uses a chart family it was meant to avoid")
        seen.add(key)
    if seen != expected:
        raise ValueError("At least one smaller chart family has no avoidance witness")
    return len(seen)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--witnesses", type=Path, help="also verify that pair coverage alone needs this many charts")
    parser.add_argument("--indices", action="store_true", help="print the selected indices in the 23-chart catalogue")
    parser.add_argument("--costs", type=Path, help="matching costs as a JSON array or as an axis survey")
    parser.add_argument("--cost-witnesses", type=Path, help="verify that every cheaper cover has an incidence avoidance witness")
    args = parser.parse_args()
    if args.witnesses is not None and args.verify is None:
        parser.error("Avoidance witnesses require a verified chart-family certificate")
    if args.cost_witnesses is not None and (args.verify is None or args.costs is None):
        parser.error("Cost avoidance witnesses require --verify and --costs")
    costs = None
    if args.costs is not None:
        costs = json.loads(args.costs.read_bytes())
        if costs and isinstance(costs[0], dict):
            costs = [row["costs"][row["selected_axis"]]["representatives"] for row in costs]
    graphs = [make_graph(*case) for case in CASES]
    if args.verify is None:
        records = generate_by_cost(graphs, costs) if costs is not None else generate(graphs)
        for record in records:
            print(json.dumps(record, separators=(",", ":")), flush=True)
        return
    records = sorted(map(json.loads, args.verify.read_text().splitlines()), key=lambda r: r["index"])
    if [r["index"] for r in records] != list(range(len(graphs))):
        raise ValueError("The certificate must cover each graph exactly once")
    selected = []
    offset = 0
    for graph, record in zip(graphs, records):
        count = verify(graph, record)
        selected.extend(offset + i for i in sorted(record["chosen"]))
        offset += count
    if args.indices:
        print(*selected)
    else:
        print(f"Verified coverage by {len(selected)} of the {offset} charts")
    if args.witnesses is not None:
        with args.witnesses.open() as stream:
            count = verify_minimality(graphs, records, map(json.loads, stream))
        print(f"Verified {count} avoidance witnesses for smaller subsets")
    if args.cost_witnesses is not None:
        with args.cost_witnesses.open() as stream:
            count = verify_cost_minimality(graphs, records, costs, map(json.loads, stream))
        print(f"Verified incidence avoidance for {count} cheaper chart families")


if __name__ == "__main__":
    main()
