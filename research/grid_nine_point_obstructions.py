"""Two nine-point obstructions in a chart with three directions at infinity."""

from collections import defaultdict
from itertools import combinations, permutations, product


INFINITY = (6, 7, 8)

# The first projection pairs (0,1), (2,3), and (4,5). The triples
# below list the remaining incidences in each obstruction.
PATTERNS = {
    "nine_point_squares": ((0, 2, 7), (3, 4, 7), (0, 4, 8), (1, 3, 8), (1, 2, 5), (0, 3, 5)),
    "nine_point_projection": ((1, 2, 7), (3, 4, 7), (0, 5, 7), (0, 3, 8), (2, 4, 8), (1, 5, 8)),
}


def find_nine_point_obstruction(third, triples):
    """Find one obstruction with any of the incidence model's triples at infinity."""
    for infinity in triples:
        for x, y, z in permutations(infinity):
            rows, columns, diagonals = third[x], third[y], third[z]
            if (finite := squares_pattern(third, rows, columns, diagonals)) is not None:
                kind = "nine_point_squares"
            elif (finite := projection_pattern(rows, columns, diagonals)) is not None:
                kind = "nine_point_projection"
            else:
                continue
            labels = (*finite, x, y, z)
            if len(set(labels)) == len(labels):
                premises = (*PATTERNS[kind], INFINITY, (0, 1, 6), (2, 3, 6), (4, 5, 6))
                return kind, tuple(tuple(sorted(labels[p] for p in t)) for t in premises)
    return None


def squares_pattern(third, rows, columns, diagonals):
    for u, (v, w, t) in enumerate(zip(rows, columns, diagonals)):
        if min(v, w, t) < 0:
            continue
        r, s = rows[w], rows[t]
        if (r >= 0 and s >= 0 and columns[r] == t and diagonals[v] == r
                and third[v][w] == s and third[u][r] == s):
            return u, v, w, r, t, s
    return None


def projection_pattern(rows, columns, diagonals):
    for u, v in enumerate(rows):
        if v < 0 or (w := columns[v]) < 0 or (r := rows[w]) < 0 or diagonals[u] != r:
            continue
        if (t := columns[r]) >= 0 and (s := rows[t]) >= 0 and columns[s] == u:
            if diagonals[w] == t and diagonals[s] == v:
                return u, v, w, r, t, s
    return None


def fixed_nine_point_clauses(graph, variables, fixed):
    """Return six-literal exclusions when the first projection matching is fixed."""
    infinity = tuple(graph["infinity_triple"])
    axis = graph.get("fixed_axis", infinity[0])
    other_axes = tuple(point for point in infinity if point != axis)
    pairs = [tuple(point for point in triple if point != axis) for triple in fixed]
    if (any(len(pair) != 2 or not set(pair).isdisjoint(infinity) for pair in pairs)
            or len({point for pair in pairs for point in pair}) != 2 * len(pairs)):
        raise ValueError("Nine-point clauses require disjoint finite pairs through one infinity point")
    clauses = {}
    for chosen in combinations(pairs, 3):
        for rows in permutations(chosen):
            for flips in product((0, 1), repeat=3):
                finite = tuple(point for pair, flip in zip(rows, flips) for point in (pair[flip], pair[1 - flip]))
                for y, z in (other_axes, other_axes[::-1]):
                    points = (*finite, axis, y, z)
                    for kind, pattern in PATTERNS.items():
                        triples = [tuple(sorted(points[p] for p in triple)) for triple in pattern]
                        if all(triple in variables for triple in triples):
                            clauses[tuple(sorted(-variables[triple] for triple in triples))] = kind
    return clauses


def verify_nine_point_patterns():
    """Recheck each obstruction using only no-four and the affine sign constraints."""
    from pysat.solvers import Solver

    from grid_affine_signs import affine_sign_clauses
    from leave_incidence_sat import ordered_chart_clauses

    graph = dict(vertices=9, edges=[], infinity_triple=INFINITY)
    variables = {triple: index for index, triple in enumerate(combinations(range(9), 3), start=1)}
    pair_uses = defaultdict(list)
    for triple, variable in variables.items():
        for pair in combinations(triple, 2):
            pair_uses[pair].append(variable)
    clauses = [[variables[INFINITY]]]
    clauses.extend([-a, -b] for uses in pair_uses.values() for a, b in combinations(uses, 2))
    order, comparisons = ordered_chart_clauses(graph, variables, len(variables))
    clauses.extend(order)
    clauses.extend(affine_sign_clauses(graph, variables, comparisons, max(comparisons.values())))
    fixed = ((0, 1, 6), (2, 3, 6), (4, 5, 6))
    with Solver(name="cadical195", bootstrap_with=clauses) as generator:
        with Solver(name="glucose42", bootstrap_with=clauses) as verifier:
            base = [variables[t] for t in fixed]
            if not all(solver.solve(assumptions=base) for solver in (generator, verifier)):
                raise ArithmeticError("The affine formula rejects the three fixed pairs alone")
            for kind, pattern in PATTERNS.items():
                assumed = [*base, *(variables[tuple(sorted(t))] for t in pattern)]
                if any(solver.solve(assumptions=assumed) for solver in (generator, verifier)):
                    raise ArithmeticError(f"The nine-point obstruction did not verify: {kind}")
    return len(PATTERNS)


if __name__ == "__main__":
    print(f"Verified {verify_nine_point_patterns()} nine-point obstructions")
