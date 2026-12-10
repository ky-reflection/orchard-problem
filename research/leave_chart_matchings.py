"""Enumerate one axis matching per orbit of the interchangeable finite labels."""

import argparse
from collections import defaultdict
from itertools import combinations, product
import json
from pathlib import Path


def axis_groups(graph, axis):
    infinity = set(graph["infinity_triple"])
    edges = set(map(tuple, graph["edges"]))
    omitted, = (b if a == axis else a for a, b in edges if axis in (a, b))
    finite = set(range(graph["vertices"])) - infinity - {omitted}
    groups = [tuple(sorted(finite.intersection(group))) for group in graph.get("sorted_groups", ())]
    grouped = [p for group in groups for p in group]
    if len(grouped) != len(set(grouped)):
        raise ValueError("Matching groups must be disjoint")
    groups = [group for group in groups if group] + [(p,) for p in sorted(finite - set(grouped))]
    neighbors = defaultdict(set)
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    for group in groups:
        for a, b in zip(group, group[1:]):
            if neighbors[a] - {b} != neighbors[b] - {a}:
                raise ValueError("The group must consist of interchangeable labels")
    allowed = set()
    for a, left in enumerate(groups):
        for b in range(a, len(groups)):
            pairs = combinations(left, 2) if a == b else product(left, groups[b])
            statuses = {tuple(sorted(pair)) not in edges for pair in pairs}
            if len(statuses) > 1:
                raise ValueError("The group pair needs both an ordinary and a nonordinary edge")
            if True in statuses:
                allowed.add((a, b))
    return tuple(groups), allowed


def matchings(graph, axis):
    groups, allowed = axis_groups(graph, axis)

    def complete(remaining, earliest):
        a = next((i for i, group in enumerate(remaining) if group), None)
        if a is None:
            yield ()
            return
        for b in range(max(a, earliest), len(remaining)):
            if ((a, b) not in allowed or not remaining[b] or
                    (a == b and len(remaining[a]) < 2)):
                continue
            rest = list(remaining)
            first, rest[a] = rest[a][0], rest[a][1:]
            second, rest[b] = rest[b][0], rest[b][1:]
            pair = tuple(sorted((first, second)))
            for matching in complete(rest, b if rest[a] else 0):
                yield (pair, *matching)

    yield from complete(groups, 0)


def interchangeable_pairs(graph, pairs):
    groups = {p: i for i, members in enumerate(graph.get("sorted_groups", ())) for p in members}
    by_type = defaultdict(list)
    for pair in pairs:
        labeled = sorted((groups.get(point, graph["vertices"] + point), point) for point in pair)
        by_type[tuple(color for color, _ in labeled)].append(tuple(point for _, point in labeled))
    return [tuple(zip(first, second)) for bucket in by_type.values() for first, second in zip(bucket, bucket[1:])]


def verify_orbit_cover(graph, axis, rows):
    """Check each reduction witness directly on the ordinary graph and the two matchings."""
    matches = list(matchings(graph, axis))
    if len(rows) != len(matches):
        raise ValueError("The orbit cover must give one row per matching")
    vertices = set(range(graph["vertices"]))
    infinity = set(graph["infinity_triple"])
    ordinary = set(map(tuple, graph["edges"]))
    representatives = set()
    for index, (representative, image) in enumerate(rows):
        if representative == index:
            representatives.add(index)
        if representative not in representatives:
            raise ValueError(f"Matching {index} refers to a missing representative")
        if (len(image) != len(vertices) or set(image) != vertices or image[axis] != axis
                or {image[p] for p in infinity} != infinity):
            raise ValueError(f"Matching {index} has a permutation that changes the chart")
        if {tuple(sorted((image[a], image[b]))) for a, b in ordinary} != ordinary:
            raise ValueError(f"Matching {index} has a permutation that changes ordinary edges")
        if {tuple(sorted((image[a], image[b]))) for a, b in matches[index]} != set(matches[representative]):
            raise ValueError(f"Matching {index} does not map to representative {representative}")
    return sorted(representatives)


def orbit_cover(graph, axis):
    """Generate permutations carrying each matching to the first member of its chart orbit."""
    from igraph import Graph

    n = graph["vertices"]
    infinity = set(graph["infinity_triple"])
    colors = [int(p in infinity) for p in range(n)]
    colors[axis] = 2
    ordinary = list(map(tuple, graph["edges"]))
    representatives = {}
    rows = []
    for index, pairs in enumerate(matchings(graph, axis)):
        # A separately colored vertex per matching edge lets canonical labeling
        # distinguish those edges from the ordinary ones while allowing pair swaps.
        edges = ordinary + [(p, n + j) for j, pair in enumerate(pairs) for p in pair]
        marked = colors + [3] * len(pairs)
        normalized = Graph(n=len(marked), edges=edges).canonical_permutation(color=marked)
        positions = {old: new for new, old in enumerate(normalized)}
        signature = (tuple(marked[p] for p in normalized),
                     tuple(sorted(tuple(sorted((positions[a], positions[b]))) for a, b in edges)))
        if signature not in representatives:
            representatives[signature] = index, normalized
        representative, labels = representatives[signature]
        rows.append((representative, tuple(labels[positions[p]] for p in range(n))))
    verify_orbit_cover(graph, axis, rows)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("charts", type=Path)
    parser.add_argument("--case", type=int, required=True)
    parser.add_argument("--axis", type=int, choices=(0, 1, 2), default=0)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--list", action="store_true", help="print all matchings instead of the count")
    mode.add_argument("--orbit-cover", action="store_true", help="write explicit permutations for the full chart symmetry reduction")
    mode.add_argument("--verify-orbit-cover", type=Path, help="replay an orbit cover without canonical labeling")
    args = parser.parse_args()
    graph = json.loads(args.charts.read_text())["graphs"][args.case]
    axis = graph["infinity_triple"][args.axis]
    matches = matchings(graph, axis)
    if args.orbit_cover:
        rows = orbit_cover(graph, axis)
        print(json.dumps(dict(case=args.case, fixed_axis=args.axis, rows=rows), separators=(",", ":")))
    elif args.verify_orbit_cover:
        report = json.loads(args.verify_orbit_cover.read_bytes())
        if (report["case"], report["fixed_axis"]) != (args.case, args.axis):
            parser.error("The recorded case and fixed axis must match the selected chart")
        reduced = verify_orbit_cover(graph, axis, report["rows"])
        print(f"Verified {len(report['rows'])} matchings with {len(reduced)} representatives")
    elif args.list:
        for matching in matches:
            print(json.dumps(matching, separators=(",", ":")))
    else:
        print(sum(1 for _ in matches))


if __name__ == "__main__":
    main()
