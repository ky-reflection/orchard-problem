"""Exclude short combinations of diagonal ties using strictly positive axis gaps."""

from itertools import combinations


def interval(a, b):
    low, high = sorted((a, b))
    return (1 << high) - (1 << low)


def strictly_nonnegative(positive, negative):
    """Check a sum of up to three signed indicator vectors coordinatewise."""
    all_pos = 0
    twice_pos = 0
    all_neg = 0
    for p, n in zip(positive, negative):
        if n & all_neg:
            return False
        twice_pos |= p & all_pos
        all_pos |= p
        all_neg |= n
    return not (all_neg & ~all_pos) and bool((all_pos & ~all_neg) | twice_pos)


def diagonal_clauses(x, y, diagonals, use_three=True):
    """Return forbidden ties and the signed gap combinations certifying them."""
    width = max(x)
    rows = [(a, b, literal, interval(x[a], x[b]), interval(y[a], y[b]) << width)
            for (a, b), literal in diagonals.items()]
    disjoint = [[False] * len(rows) for _ in rows]
    proofs = {}
    for i, j in combinations(range(len(rows)), 2):
        a, b, l, p, n = rows[i]
        c, d, r, q, m = rows[j]
        if len({a, b, c, d}) != 4:
            continue
        if strictly_nonnegative((p, m), (n, q)):
            proofs[-l, -r] = (1, -1)
        elif strictly_nonnegative((n, q), (p, m)):
            proofs[-l, -r] = (-1, 1)
        else:
            disjoint[i][j] = True
    if use_three:
        for i, j, k in combinations(range(len(rows)), 3):
            if not (disjoint[i][j] and disjoint[j][k] and disjoint[i][k]):
                continue
            selected = (rows[i], rows[j], rows[k])
            for flip in range(3):
                coefficients = tuple(-1 if t == flip else 1 for t in range(3))
                p = tuple(row[3] if c == 1 else row[4] for row, c in zip(selected, coefficients))
                n = tuple(row[4] if c == 1 else row[3] for row, c in zip(selected, coefficients))
                clause = tuple(-row[2] for row in selected)
                if strictly_nonnegative(p, n):
                    proofs[clause] = coefficients
                    break
                if strictly_nonnegative(n, p):
                    proofs[clause] = tuple(-c for c in coefficients)
                    break
    return proofs
