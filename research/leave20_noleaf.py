"""Generate ordinary graphs and three-leaf charts for the 20-point, 58-line case."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, permutations
import json


CASES = (
    ((7, 3, 3, 3), ()),
    ((5, 5, 3, 3), ()),
    ((5, 3, 3, 3, 3), ((0, 1),)),
    ((5, 3, 3, 3, 3), ((1, 2),)),
    ((3, 3, 3, 3, 3, 3), ((0, 1), (1, 2))),
    ((3, 3, 3, 3, 3, 3), ((0, 1), (2, 3))),
)

DEGREE_SEQUENCES = ((7, 7), (7, 5, 3), (7, 3, 3, 3), (5, 5, 5),
                    (5, 5, 3, 3), (5, 3, 3, 3, 3), (3, 3, 3, 3, 3, 3))


def attach_leaves(degrees, internal, vertices=20):
    count = len(degrees)
    internal_degree = Counter(point for edge in internal for point in edge)
    leaves = []
    edges = list(internal)
    next_leaf = count
    for hub, degree in enumerate(degrees):
        stop = next_leaf + degree - internal_degree[hub]
        group = tuple(range(next_leaf, stop))
        leaves.append(group)
        edges.extend((hub, leaf) for leaf in group)
        next_leaf = stop
    isolated_edges = list(zip(range(next_leaf, vertices, 2), range(next_leaf + 1, vertices, 2)))
    edges.extend(isolated_edges)
    assert next_leaf <= vertices and (vertices - next_leaf) % 2 == 0
    assert 2 * len(edges) == sum(degrees) + vertices - count
    return leaves, edges, isolated_edges


def make_graph(degrees, internal):
    leaves, edges, isolated_edges = attach_leaves(degrees, internal)
    assert not isolated_edges
    hub = next(i for i, degree in enumerate(degrees) if degree == 3 and leaves[i])
    leaf = leaves[hub][0]
    labels = [leaf, hub, *(i for i in range(20) if i not in (leaf, hub))]
    permutation = {point: i for i, point in enumerate(labels)}
    relabeled_edges = sorted(tuple(sorted(permutation[i] for i in edge)) for edge in edges)
    groups = [sorted(permutation[i] for i in group if i != leaf) for group in leaves]
    return dict(vertices=20, edges=relabeled_edges, infinity_edge=(0, 1),
                sorted_groups=[group for group in groups if len(group) > 1])


def hub_graphs(degrees, minimum_edges=0):
    h = len(degrees)
    available = tuple(combinations(range(h), 2))
    symmetries = [p for p in permutations(range(h)) if tuple(degrees[i] for i in p) == degrees]
    for count in range(minimum_edges, min(len(available), sum(degrees) // 2) + 1):
        for internal in combinations(available, count):
            used = Counter(i for pair in internal for i in pair)
            if any(used[i] > degree for i, degree in enumerate(degrees)):
                continue
            if any(tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in internal)) < internal
                   for p in symmetries):
                continue
            yield internal


def ordinary_graphs():
    for degrees in DEGREE_SEQUENCES:
        h = len(degrees)
        minimum_edges = max(0, h - 4)
        if degrees == (7, 7):
            minimum_edges = 1  # Deleting a nonordinary pair of degree seven leaves 47 triples.
        for internal in hub_graphs(degrees, minimum_edges):
            leaves, edges, leaf_edges = attach_leaves(degrees, internal)
            if len(leaf_edges) != len(internal) + 4 - h:
                raise ArithmeticError("Incorrect number of isolated edges")
            groups = [g for g in (*leaves, *leaf_edges) if len(g) > 1]
            yield dict(vertices=20, degrees=degrees, internal_edges=internal, edges=sorted(edges),
                       leaf_edges=leaf_edges, sorted_groups=groups)


def leaf_charts(graph):
    edges = {tuple(pair) for pair in graph["edges"]}
    degree = Counter(point for pair in edges for point in pair)
    hubs = sorted(point for point in degree if degree[point] > 1)
    internal = {pair for pair in edges if all(i in hubs for i in pair)}
    leaf_groups = defaultdict(list)
    for i, j in edges:
        if degree[i] == 1:
            leaf_groups[j].append(i)
        if degree[j] == 1:
            leaf_groups[i].append(j)
    symmetries = []
    for image in permutations(hubs):
        label = dict(zip(hubs, image))
        if (any(degree[i] != degree[j] for i, j in label.items()) or
                {tuple(sorted(label[i] for i in pair)) for pair in internal} != internal):
            continue
        symmetries.append(label)
    for hubs_on_chart in combinations(hubs, 3):
        orbit = {tuple(sorted(label[i] for i in hubs_on_chart)) for label in symmetries}
        if min(orbit) != hubs_on_chart:
            continue
        triangle = tuple(sorted(min(leaf_groups[hub]) for hub in hubs_on_chart))
        groups = [sorted(set(group) - set(triangle)) for group in leaf_groups.values()]
        yield dict(graph, sorted_groups=[group for group in groups if len(group) > 1],
                   infinity_triple=triangle, chart_hubs=hubs_on_chart, chart_orbit_size=len(orbit))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--charts", action="store_true", help="split by the three ordinary neighbours at infinity")
    mode.add_argument("--all-graphs", action="store_true", help="include graphs with ordinary edges between leaves")
    args = parser.parse_args()
    if args.all_graphs:
        graphs = list(ordinary_graphs())
    else:
        graphs = [make_graph(*case) for case in CASES]
        if args.charts:
            graphs = [dict(chart, parent=index) for index, graph in enumerate(graphs) for chart in leaf_charts(graph)]
    print(json.dumps(dict(graphs=graphs), indent=2))


if __name__ == "__main__":
    main()
