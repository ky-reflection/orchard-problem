"""Enumerate the nonisolated parts of simple even-degree graphs of fixed size."""

import argparse
from collections import Counter
import json

from igraph import Graph


def cycle_partitions(edges, max_part):
    if edges == 0:
        yield ()
    for part in range(min(edges, max_part), 2, -1):
        for rest in cycle_partitions(edges - part, part):
            yield (part,) + rest


def add_cycle(graph, vertices, length):
    def extend(path, available):
        if len(path) == length:
            if (path[0], path[-1]) not in graph:
                yield frozenset(
                    tuple(sorted((a, b))) for a, b in zip(path, path[1:] + path[:1])
                ), available
            return
        for point in range(path[0] + 1, available + 1):
            if point in path or tuple(sorted((path[-1], point))) in graph:
                continue
            yield from extend(path + (point,), max(available, point + 1))

    # Split the cyclic symmetry by starting at its smallest label. New
    # vertices can be relabeled in the order they occur on this traversal.
    for start in range(vertices + 1):
        yield from extend((start,), max(vertices, start + 1))


def canonical(edges, vertices):
    graph = Graph(n=vertices, edges=edges, directed=False)
    canon = graph.permute_vertices(graph.canonical_permutation())
    return tuple(sorted(tuple(sorted(edge)) for edge in canon.get_edgelist())), vertices


def enumerate_graphs(edges, max_degree=None):
    found = set()
    by_partition = []
    for partition in cycle_partitions(edges, edges):
        graphs = {((), 0)}
        for length in partition:
            after = set()
            for edge_list, vertices in graphs:
                graph = frozenset(edge_list)
                for cycle, size in add_cycle(graph, vertices, length):
                    combined = graph | cycle
                    if max_degree is not None and max(Counter(i for edge in combined for i in edge).values()) > max_degree:
                        continue
                    after.add(canonical(combined, size))
            graphs = after
        found.update(graphs)
        by_partition.append({"partition": partition, "graphs": len(graphs)})
    return sorted(found, key=lambda g: (g[1], g[0])), by_partition


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edges", type=int)
    parser.add_argument("--max-degree", type=int)
    args = parser.parse_args()
    graphs, partitions = enumerate_graphs(args.edges, args.max_degree)
    print(json.dumps({
        "edge_count": args.edges,
        "partitions": partitions,
        "graphs": [{"edges": edges, "vertices": vertices} for edges, vertices in graphs],
    }, indent=2))


if __name__ == "__main__":
    main()
