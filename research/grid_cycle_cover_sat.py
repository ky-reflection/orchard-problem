"""Enforce the surviving common-neighbor cycle supports in an incidence SAT search."""

from itertools import combinations, permutations, product

from pysat.card import CardEnc
from pysat.formula import IDPool

from grid_same_neighbor import certified_twenty_chart


def cycle_third_options(graph, variables):
    if graph["vertices"] != 20 or len(graph["edges"]) != 16:
        raise ValueError("The audited singleton profiles apply to 20 points and 16 ordinary lines")
    neighbors = [set() for _ in range(graph["vertices"])]
    for a, b in graph["edges"]:
        neighbors[a].add(b)
        neighbors[b].add(a)
    options = {}
    for hub, spokes in enumerate(neighbors):
        leaves = sorted(p for p in spokes if len(neighbors[p]) == 1)
        for first, second in combinations(leaves, 2):
            choices = []
            for last in range(graph["vertices"]):
                triple = tuple(sorted((first, second, last)))
                if triple in variables:
                    degree = len(neighbors[last]) if certified_twenty_chart(neighbors, hub, first, second, last) else 0
                    choices.append((last, variables[triple], degree))
            options[first, second] = hub, choices
    return options


def cycle_pair_clauses(vertices, first, second, hub, eligible, variables, pool):
    """On a qualifying chart, the two pencil involutions have support 8 or 2+6."""
    points = sorted(set(range(vertices)) - {first, second, hub})
    guard = pool.id(("audited-chart", first, second))
    clauses = [[-guard, *eligible], *([-choice, guard] for choice in eligible)]
    successor = {(p, q): pool.id(("pencil-product", first, second, p, q)) for p, q in permutations(points, 2)}
    square = {(p, q): pool.id(("pencil-product-square", first, second, p, q)) for p, q in product(points, repeat=2)}
    for middle in points:
        for p, q in permutations((p for p in points if p != middle), 2):
            left = variables.get(tuple(sorted((first, p, middle))))
            right = variables.get(tuple(sorted((second, middle, q))))
            if left is not None and right is not None:
                clauses.append([-guard, -left, -right, successor[p, q]])
        outside = [p for p in points if p != middle]
        for p, q in product(outside, repeat=2):
            clauses.append([-guard, -successor[p, middle], -successor[middle, q], square[p, q]])
    # The product has no fixed points: the two pencil triples could not both
    # contain the same finite pair. It moves two positions along each cycle. A 4-cycle
    # in the product gives a reciprocal pair of distinct square successors.
    for p, q in permutations(points, 2):
        clauses.append([-guard, -square[p, q], -successor[q, p]])
    for p, q in combinations(points, 2):
        clauses.append([-guard, -square[p, q], -square[q, p]])
    # Each alternating cycle with two rows contributes four fixed points of the square.
    bound = CardEnc.atmost([square[p, p] for p in points], bound=4, vpool=pool)
    clauses.extend([-guard, *clause] for clause in bound.clauses)
    return clauses


def closed_cycle_clauses(graph, variables, top_id):
    pool = IDPool(start_from=top_id + 1)
    clauses = []
    for (first, second), (hub, options) in cycle_third_options(graph, variables).items():
        if eligible := [lit for _, lit, degree in options if degree in (1, 3)]:
            clauses.extend(cycle_pair_clauses(graph["vertices"], first, second, hub, eligible, variables, pool))
    return clauses
