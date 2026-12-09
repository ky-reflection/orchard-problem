"""Count 20-point ordinary graphs that can result from deleting a 21st point."""

from collections import Counter
from itertools import combinations

from leave20_noleaf import ordinary_graphs


def minimum_leaf_edges(graph, degree):
    edges = graph["edges"]
    degrees = Counter(point for edge in edges for point in edge)
    if max(degrees.values()) > degree + 1:
        return None
    # Restoring the point removes a matching from the ordinary graph.
    # An unmatched vertex gains a new ordinary edge to the restored point.
    must_match = sum(1 << point for point, d in degrees.items() if d == degree + 1)
    leaf_edges = set(graph["leaf_edges"])
    masks = [(1 << a | 1 << b, (a, b) in leaf_edges) for a, b in edges]
    minimum = None
    for matching in combinations(masks, (20 - degree) // 2):
        used = 0
        for mask, _ in matching:
            if used & mask:
                break
            used |= mask
        else:
            if must_match & ~used:
                continue
            count = sum(is_leaf_edge for _, is_leaf_edge in matching)
            minimum = count if minimum is None else min(minimum, count)
    return minimum


def main():
    graphs = list(ordinary_graphs())
    for degree in (4, 6):
        counts = Counter(minimum_leaf_edges(graph, degree) for graph in graphs)
        incompatible = counts.pop(None, 0)
        print(f"Degree {degree}: {len(graphs) - incompatible} compatible ordinary graphs")
        print("Minimum number of leaf edges per matching:", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
