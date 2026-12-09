"""Certify lower bounds for three-leaf charts and their paired leaves."""

import argparse
from itertools import combinations
import json
from pathlib import Path

from leave20_noleaf import ordinary_graphs
from leave_incidence_sat import leaf_chart_bound


def allowed_pairs_and_triples(graph):
    ordinary = {tuple(edge) for edge in graph["edges"]}
    pairs = tuple(p for p in combinations(range(20), 2) if p not in ordinary)
    triples = tuple(t for t in combinations(range(20), 3) if ordinary.isdisjoint(combinations(t, 2)))
    return pairs, triples


def weighted_pair_bound(graph, record, eligible):
    pairs, triples = allowed_pairs_and_triples(graph)
    scale = record["scale"]
    if type(scale) is not int or scale < 1:
        raise ValueError("The denominator must be a positive integer")
    weights = {}
    for a, b, coefficient in record["weights"]:
        if (a, b) not in pairs or (a, b) in weights or type(coefficient) is not int:
            raise ValueError("Invalid or repeated pair weight")
        weights[a, b] = coefficient
    for triple in triples:
        weight = sum(weights.get(p, 0) for p in combinations(triple, 2))
        if weight > scale * (triple in eligible):
            raise ValueError(f"The weighted inequality fails on {triple}")
    # Each nonordinary pair contributes exactly once to the sum over selected triples.
    return (sum(weights.values()) + scale - 1) // scale


def verify(graph, record):
    eligible, elementary = leaf_chart_bound(graph)
    lower = weighted_pair_bound(graph, record, eligible)
    if record["lower"] != lower or record["elementary"] != elementary or lower <= elementary:
        raise ValueError("The certificate does not give the claimed improvement")
    return lower


def find_certificate(graph, eligible):
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix

    scale = 720720000
    pairs, triples = allowed_pairs_and_triples(graph)
    indices = {p: i for i, p in enumerate(pairs)}
    rows = [indices[p] for t in triples for p in combinations(t, 2)]
    columns = [i for i, _ in enumerate(triples) for _ in range(3)]
    matrix = csc_matrix(([1] * len(rows), (rows, columns)), shape=(len(pairs), len(triples)))
    objective = [int(t in eligible) for t in triples]
    result = linprog(objective, A_eq=matrix, b_eq=[1] * len(pairs), method="highs")
    if not result.success:
        raise ArithmeticError(f"Fractional triangle-cover problem failed: {result.message}")
    weights = [round(scale * value) for value in result.eqlin.marginals]
    excess = max(sum(weights[indices[p]] for p in combinations(t, 2)) - scale * value
                 for t, value in zip(triples, objective))
    if excess > 0:
        correction = (excess + 2) // 3
        weights = [w - correction for w in weights]
    return dict(lower=(sum(weights) + scale - 1) // scale, scale=scale,
                weights=[(*p, weight) for p, weight in zip(pairs, weights) if weight])


def generate(graphs):
    for index, graph in enumerate(graphs):
        eligible, elementary = leaf_chart_bound(graph)
        proof = find_certificate(graph, eligible)
        if proof["lower"] > elementary:
            record = dict(proof, index=index, elementary=elementary)
            verify(graph, record)
            yield record


def paired_leaf_groups(graph):
    paired = {point for edge in graph["leaf_edges"] for point in edge}
    eligible, _ = leaf_chart_bound(graph)
    return [{triple for triple in eligible if len(paired.intersection(triple)) >= k}
            for k in range(1, min(3, len(graph["leaf_edges"])) + 1)]


def generate_paired(graphs):
    for index, graph in enumerate(graphs):
        if len(graph["leaf_edges"]) < 2:
            continue
        groups = paired_leaf_groups(graph)
        for k in range(len(groups), 0, -1):
            proof = find_certificate(graph, groups[k - 1])
            if proof["lower"] > 0:
                yield dict(proof, index=index, paired_leaves=k)
                break
        else:
            raise ArithmeticError("No certificate for a chart using a paired leaf")


def verify_paired(graphs, records):
    expected = {i for i, graph in enumerate(graphs) if len(graph["leaf_edges"]) >= 2}
    counts = {}
    for record in records:
        index = record["index"]
        if index not in expected:
            raise ValueError("Unexpected or repeated paired-leaf certificate")
        expected.remove(index)
        groups = paired_leaf_groups(graphs[index])
        k = record["paired_leaves"]
        if type(k) is not int or not 1 <= k <= len(groups):
            raise ValueError("Invalid number of paired leaves")
        lower = weighted_pair_bound(graphs[index], record, groups[k - 1])
        if lower != record["lower"] or lower <= 0:
            raise ValueError("The selected chart family is not certified to occur")
        counts[k] = counts.get(k, 0) + 1
    if expected:
        raise ValueError("Missing paired-leaf certificates")
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--paired", action="store_true", help="certify charts using endpoints of ordinary leaf pairs")
    args = parser.parse_args()
    graphs = list(ordinary_graphs())
    if args.paired:
        if args.verify is not None:
            counts = verify_paired(graphs, map(json.loads, args.verify.read_text().splitlines()))
            print("Verified paired-leaf chart certificates:", dict(sorted(counts.items())))
        else:
            for record in generate_paired(graphs):
                print(json.dumps(record, separators=(",", ":")), flush=True)
        return
    if args.verify is not None:
        seen = set()
        for record in map(json.loads, args.verify.read_text().splitlines()):
            i = record["index"]
            if i in seen or not 0 <= i < len(graphs):
                raise ValueError("Repeated or invalid ordinary graph index")
            verify(graphs[i], record)
            seen.add(i)
        print(f"Verified {len(seen)} weighted-pair certificates")
        return
    for record in generate(graphs):
        print(json.dumps(record, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
