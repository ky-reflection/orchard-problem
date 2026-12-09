"""Necessary determinant-sign relations for an affine grid with three directions at infinity."""

from itertools import combinations, product


def sign(value):
    return (value > 0) - (value < 0)


def orientation(triple):
    return -1 if sum(a > b for a, b in combinations(triple, 2)) & 1 else 1


def fixed_sign(triple, x, y, slope):
    a, b, c = triple
    finite = len(x)
    if c < finite:
        i, j, k = sorted(triple, key=x.__getitem__)
        left = sign(x[j] - x[i]) * sign(y[k] - y[j])
        right = sign(x[k] - x[j]) * sign(y[j] - y[i])
        if left * right <= 0:
            return orientation((i, j, k)) * sign(left - right)
    elif b < finite:
        if c == finite:
            return sign(x[b] - x[a])
        if c == finite + 1:
            return sign(y[a] - y[b])
    elif a < finite:
        return slope if b == finite + 1 else -1
    else:
        return 0
    return None


def sign_clauses(x, y, slope, collinear, comparisons, pool, max_unknown=4):
    """Build selected three-term Grassmann--Pluecker relations with fixed signs substituted."""
    vertices = len(x) + 3
    fixed = {}
    unknown = {}
    clauses = []
    for triple in combinations(range(vertices), 3):
        a, b, c = triple
        value = fixed_sign(triple, x, y, slope)
        zero = collinear.get(triple)
        if value is not None:
            fixed[triple] = value
            if value == 0 and zero is None:
                clauses.append([])
            if zero is not None:
                clauses.append([zero if value == 0 else -zero])
            continue

        plus, minus = (pool.id(("sign", triple, s)) for s in (1, -1))
        unknown[triple] = plus, minus
        clauses.append([-plus, -minus])
        if zero is None:
            clauses.append([plus, minus])
        else:
            clauses.extend(([-plus, -zero], [-minus, -zero], [plus, minus, zero]))
        if c == vertices - 1:
            if slope == 1:
                forward, backward = comparisons[a, b], comparisons[b, a]
            else:
                forward, backward = comparisons[b, a], comparisons[a, b]
            clauses.extend(([-plus, forward], [-plus, -backward], [-forward, backward, plus],
                            [-minus, backward], [-minus, -forward], [-backward, forward, minus]))

    possibilities = {t: (1, -1, 0) if t in collinear else (1, -1) for t in unknown}
    negative = {t: {1: (-p,), -1: (-m,), 0: (p, m)} for t, (p, m) in unknown.items()}
    for five in combinations(range(vertices), 5):
        for pivot in five:
            a, b, c, d = (point for point in five if point != pivot)
            terms = []
            for left, right, factor in (((a, b), (c, d), 1), ((a, c), (b, d), -1), ((a, d), (b, c), 1)):
                i, j = (pivot, *left), (pivot, *right)
                first, second = tuple(sorted(i)), tuple(sorted(j))
                if fixed.get(first) == 0 or fixed.get(second) == 0:
                    continue
                coefficient = factor * orientation(i) * orientation(j)
                terms.append((first, second, coefficient))
            variables = tuple(t for a, b, _ in terms for t in (a, b) if t in unknown)
            if len(variables) > max_unknown:
                continue
            for values in product(*(possibilities[t] for t in variables)):
                assignment = dict(zip(variables, values))
                signs = {coefficient * (assignment[a] if a in assignment else fixed[a])
                         * (assignment[b] if b in assignment else fixed[b]) for a, b, coefficient in terms}
                signs.discard(0)
                if len(signs) == 1:
                    clauses.append([literal for t, value in assignment.items() for literal in negative[t][value]])
    return clauses
