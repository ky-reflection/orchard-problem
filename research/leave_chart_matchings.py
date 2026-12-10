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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("charts", type=Path)
    parser.add_argument("--case", type=int, required=True)
    parser.add_argument("--axis", type=int, choices=(0, 1, 2), default=0)
    parser.add_argument("--list", action="store_true", help="print all matchings instead of the count")
    args = parser.parse_args()
    graph = json.loads(args.charts.read_text())["graphs"][args.case]
    axis = graph["infinity_triple"][args.axis]
    matches = matchings(graph, axis)
    if args.list:
        for matching in matches:
            print(json.dumps(matching, separators=(",", ":")))
    else:
        print(sum(1 for _ in matches))


if __name__ == "__main__":
    main()
