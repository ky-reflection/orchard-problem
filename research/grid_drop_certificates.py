"""Build and independently verify incidence certificates for all one-line deletions."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
import json
from pathlib import Path

from igraph import Graph

from grid_direction_symmetry import axis_matchings
from grid_exact_span import span_witness
from grid_incidence_obstructions import ordinary_leaf_supports


def canonical_incidence(triples):
    colors = [0] * 20 + [1] * len(triples)
    edges = [(point, 20 + index) for index, triple in enumerate(triples) for point in triple]
    graph = Graph(n=len(colors), edges=edges)
    graph.vs["label"] = list(range(len(colors)))
    canon = graph.permute_vertices(graph.canonical_permutation(color=colors))
    image = {old: new for new, old in enumerate(i for i in canon.vs["label"] if i < 20)}
    return tuple(sorted(tuple(sorted(image[i] for i in triple)) for triple in triples))


def deletion_types(audits):
    parents = set()
    cases = {}
    finite = set()
    for path in sorted(audits.glob("*/audit.json")):
        audit = json.loads(path.read_text())
        support = tuple(map(int, audit["support"].split("+")))
        axes = tuple((a, b, label) for label, mates in enumerate(axis_matchings(support), 18)
                     for a, b in enumerate(mates) if a < b)
        for order in audit["certificates"]:
            for index, pattern in enumerate(order.get("patterns", ())):
                original = (*axes, *map(tuple, pattern["finite_triples"]))
                if len(original) != 59:
                    raise ValueError("Expected a fifty-nine-line parent")
                parents.add(canonical_incidence(original))
                for i, dropped in enumerate(original):
                    remaining = canonical_incidence(original[:i] + original[i + 1:])
                    if i >= len(axes):
                        finite.add(remaining)
                    cases.setdefault(remaining, dict(support=audit["support"], order=order["order"],
                                                     pattern=index, dropped=dropped))
    if set(cases) != finite:
        raise ValueError("A deletion at infinity lacks a representative among finite deletions")
    return parents, cases


def chart_polynomials(triples, infinity=None):
    import sympy as sp

    from grid_twenty_drop_one import poly_terms

    third = [[-1] * 20 for _ in range(20)]
    if len(triples) != 58:
        raise ValueError("Expected fifty-eight three-point lines")
    for a, b, c in triples:
        if not 0 <= a < b < c < 20:
            raise ValueError("A triple needs three ordered distinct point labels")
        for i, j, k in ((a, b, c), (a, c, b), (b, c, a)):
            if third[i][j] >= 0:
                raise ValueError("Two triples use the same point pair")
            third[i][j] = third[j][i] = k
    ordinary_pairs = {pair for pair, _ in ordinary_leaf_supports(third)}
    infinity = min(ordinary_pairs) if infinity is None else tuple(infinity)
    if infinity not in ordinary_pairs:
        raise ValueError("The chart requires an ordinary line joining two leaves")
    remaining = set(range(20)) - set(infinity)
    labels = []
    for direction in infinity:
        pairs = [(i, third[direction][i]) for i in sorted(remaining) if i < third[direction][i]]
        labels.append({point: rank for rank, pair in enumerate(pairs) for point in pair})
    axes = ((sp.S.Zero, *sp.symbols("x1:8"), sp.S.One),
            (sp.S.Zero, *sp.symbols("y1:8"), sp.S.One))
    variables = (*axes[0][1:-1], *axes[1][1:-1])
    points = {i: tuple(coordinates[label[i]] for coordinates, label in zip(axes, labels)) for i in remaining}
    polynomials = {}
    for triple in triples:
        if not set(triple) <= remaining:
            continue
        (ax, ay), (bx, by), (cx, cy) = (points[i] for i in triple)
        polynomials[triple] = poly_terms((bx - ax) * (cy - ay) - (by - ay) * (cx - ax), variables)
    targets = [(None, {(): 1})]
    for axis, coordinates in enumerate(axes):
        for i, j in combinations(range(9), 2):
            targets.append(((axis, i, j), poly_terms(coordinates[j] - coordinates[i], variables)))
    return infinity, variables, polynomials, targets


def prove(item):
    triples, parent = item
    infinity, variables, polynomials, targets = chart_polynomials(triples)
    columns = [(triple, multiplier) for triple in polynomials for multiplier in range(len(variables) + 1)]
    sources = []
    for triple, multiplier in columns:
        lift = (multiplier - 1,) if multiplier else ()
        sources.append({tuple(sorted(monomial + lift)): coefficient
                        for monomial, coefficient in polynomials[triple].items()})
    proof = span_witness(sources, [polynomial for _, polynomial in targets])
    if proof is None:
        raise ArithmeticError(f"No rational span certificate for {parent}")
    index, scale, weights = proof
    terms = defaultdict(lambda: [0] * (len(variables) + 1))
    for column, coefficient in weights:
        triple, multiplier = columns[column]
        terms[triple][multiplier] = coefficient
    record = dict(triples=triples, parent=parent, infinity=infinity, target=targets[index][0], scale=scale,
                  terms=[dict(triple=t, coefficients=coefficients) for t, coefficients in sorted(terms.items())])
    verify(record)
    return record


def verify(record):
    _, variables, polynomials, targets = chart_polynomials(tuple(map(tuple, record["triples"])), record["infinity"])
    target = None if record["target"] is None else tuple(record["target"])
    requirements = dict(targets)
    scale = record["scale"]
    if target not in requirements or type(scale) is not int or scale == 0:
        raise ValueError("The certificate must assert a nonzero constant or coincident distinct ranks")
    accumulated = Counter()
    for row in record["terms"]:
        coefficients = row["coefficients"]
        if len(coefficients) != len(variables) + 1 or any(type(n) is not int for n in coefficients):
            raise ValueError("Expected integer coefficients of an affine multiplier")
        polynomial = polynomials[tuple(row["triple"])]
        for i, coefficient in enumerate(coefficients):
            if coefficient:
                lift = (i - 1,) if i else ()
                for monomial, value in polynomial.items():
                    accumulated[tuple(sorted(lift + monomial))] += coefficient * value
    actual = {m: c for m, c in accumulated.items() if c}
    expected = {m: scale * c for m, c in requirements[target].items() if c}
    if actual != expected:
        raise ArithmeticError("The determinant combination does not match the target")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("audits", type=Path)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    parents, cases = deletion_types(args.audits)
    if args.verify:
        verified = set()
        for record in map(json.loads, args.verify.read_text().splitlines()):
            triples = tuple(map(tuple, record["triples"]))
            if triples not in cases or triples in verified:
                raise ValueError("A certificate has an unexpected or repeated incidence type")
            parent = dict(record["parent"], dropped=tuple(record["parent"]["dropped"]))
            if parent != cases[triples]:
                raise ValueError("A certificate references the wrong parent or deletion")
            verify(record)
            verified.add(triples)
        if verified != set(cases):
            raise ValueError("The certificates do not cover every deletion type")
        print(f"Verified {len(verified)} deletion types from {len(parents)} parent types")
        return
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for record in pool.map(prove, sorted(cases.items())):
            print(json.dumps(record, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
