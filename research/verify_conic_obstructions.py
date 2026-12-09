"""Replay archived Pascal certificates from the recorded three-point lines."""

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def verify_hexagon(incidence, hexagon, intersections):
    labels = (*hexagon, *intersections)
    if len(hexagon) != 6 or len(intersections) != 3 or len(set(labels)) != 9:
        raise ValueError("A Pascal hexagon needs nine distinct labels")
    for i in range(6):
        side = (hexagon[i], hexagon[(i + 1) % 6], intersections[i % 3])
        if tuple(sorted(side)) not in incidence:
            raise ValueError("A claimed opposite-side intersection is missing")


def verify(record):
    listed = [tuple(sorted(triple)) for triple in record["triples"]]
    pairs = set()
    for triple in listed:
        edges = set(combinations(triple, 2))
        if len(triple) != 3 or len(set(triple)) != 3 or not all(0 <= i < 20 for i in triple):
            raise ValueError("Expected a triple of distinct labels among the twenty points")
        if not pairs.isdisjoint(edges):
            raise ValueError("A point pair appears on two listed lines")
        pairs.update(edges)
    if len(listed) != 58:
        raise ValueError("Expected 58 three-point lines")
    incidence = set(listed)

    proof = record["proof"]
    anchor = proof["anchor"]
    on_conic = set(anchor)
    if len(anchor) != 5 or len(on_conic) != 5 or not on_conic <= set(range(20)):
        raise ValueError("Expected five distinct anchor points")
    if any(t in incidence for t in combinations(sorted(on_conic), 3)):
        raise ValueError("Three of the five anchors are collinear")
    for hexagon, intersections in proof["steps"]:
        verify_hexagon(incidence, hexagon, intersections)
        if tuple(sorted(intersections)) not in incidence or len(on_conic.intersection(hexagon)) < 5:
            raise ValueError("A converse-Pascal step needs a Pascal line and five points on the conic")
        on_conic.update(hexagon)

    if "collinear" in proof:
        triple = tuple(sorted(proof["collinear"]))
        if triple not in incidence or not set(triple) <= on_conic:
            raise ValueError("The final collinear triple must lie on the conic")
        return "collinear"
    if "conclusion" in proof:
        hexagon, intersections = proof["conclusion"]
        verify_hexagon(incidence, hexagon, intersections)
        if not set(hexagon) <= on_conic or tuple(sorted(intersections)) in incidence:
            raise ValueError("The last hexagon must be on the conic and lack a Pascal line")
        return "missing Pascal line"
    if proof.get("point_count") == len(on_conic) and len(on_conic) >= 12:
        return "conic with at least 12 points"
    raise ValueError("A certificate must conclude with a contradiction")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", type=Path)
    args = parser.parse_args()
    counts = Counter()
    with args.certificates.open() as stream:
        for line in stream:
            counts[verify(json.loads(line))] += 1
    print(f"Verified {counts.total()} certificates", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
