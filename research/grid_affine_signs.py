"""Grassmann--Pluecker sign constraints for three ordered affine projections."""

from itertools import combinations

from pysat.formula import IDPool

from grid_rank_chirotope import orientation
from leave_incidence_sat import initialize, ordered_chart_clauses


def affine_sign_clauses(graph, collinear, comparisons, top_id):
    infinity = tuple(graph["infinity_triple"])
    finite = sorted(set(range(graph["vertices"])) - set(infinity))
    pool = IDPool(start_from=top_id + 1)
    clauses = []
    signs = {}
    for triple in combinations(finite, 3):
        plus, minus = (pool.id(("determinant", triple, sign)) for sign in (1, -1))
        signs[triple] = plus, minus
        clauses.append([-plus, -minus])
        if (zero := collinear.get(triple)) is None:
            clauses.append([plus, minus])
        else:
            clauses.extend(([-plus, -zero], [-minus, -zero], [plus, minus, zero]))

    # In coordinates (y,z,1) the infinity representatives are (1,-1,0),
    # (0,1,0), (1,0,0), for the projections x=y+z, y, z respectively.
    for index, direction in enumerate(infinity):
        for a, b in combinations(finite, 2):
            forward, backward = comparisons[index, a, b], comparisons[index, b, a]
            plus, minus = (pool.id(("projection-determinant", index, a, b, sign)) for sign in (1, -1))
            if index == 1:
                ab, ba = plus, minus
            else:
                ab, ba = minus, plus
            clauses.extend(([-ab, forward], [-ab, -backward], [-forward, backward, ab],
                            [-ba, backward], [-ba, -forward], [-backward, forward, ba]))
            ordered = a, b, direction
            signs[tuple(sorted(ordered))] = (plus, minus) if orientation(ordered) > 0 else (minus, plus)

    def bracket(points):
        plus, minus = signs[tuple(sorted(points))]
        return (plus, minus) if orientation(points) > 0 else (minus, plus)

    def product_signs(first, second):
        ap, am = first
        bp, bm = second
        plus, minus = pool.id(), pool.id()
        clauses.extend(([-ap, -bp, plus], [-am, -bm, plus], [-plus, ap, am], [-plus, bp, bm],
                        [-plus, ap, bm], [-plus, am, bp],
                        [-ap, -bm, minus], [-am, -bp, minus], [-minus, ap, am], [-minus, bp, bm],
                        [-minus, ap, bp], [-minus, am, bm]))
        return plus, minus

    for pivot in finite:
        for i, j in combinations(range(3), 2):
            u, v = infinity[i], infinity[j]
            for a, b in combinations((point for point in finite if point != pivot), 2):
                first = bracket((pivot, a, b))
                if (i, j) == (1, 2):
                    first = first[::-1]
                second = product_signs(bracket((pivot, a, u)), bracket((pivot, b, v)))[::-1]
                third = product_signs(bracket((pivot, a, v)), bracket((pivot, b, u)))
                positives, negatives = zip(first, second, third)
                clauses.extend([-value, *negatives] for value in positives)
                clauses.extend([-value, *positives] for value in negatives)
    return clauses


def affine_chart_formula(graph, fixed=(), *, incidence_symmetry=False):
    if incidence_symmetry:
        variables, clauses = initialize(graph, fixed=fixed)
        # Incidence lex ordering has already chosen labels within the matching stabilizer.
        graph = dict(graph, sorted_groups=())
    else:
        variables, clauses = initialize(dict(graph, sorted_groups=(), pair_swaps=()), fixed=fixed)
    highest = max(abs(lit) for clause in clauses for lit in clause)
    order_clauses, comparisons = ordered_chart_clauses(graph, variables, highest)
    clauses.extend(order_clauses)
    clauses.extend(affine_sign_clauses(graph, variables, comparisons, max(comparisons.values())))
    return variables, clauses
