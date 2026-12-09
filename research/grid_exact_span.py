"""Find exact rational span witnesses for sparse polynomial columns."""

from collections import defaultdict
from math import gcd, lcm


def span_witness(sources, targets):
    """Find the first target in the span, returning its index, scale and source coefficients."""
    from flint import fmpz_mat

    n = len(sources)
    width = n + len(targets)
    rows = defaultdict(lambda: [0] * width)
    scales = []
    for j, polynomial in enumerate((*sources, *targets)):
        scale = lcm(*(c.denominator for c in polynomial.values()))
        scales.append(scale)
        for monomial, coefficient in polynomial.items():
            if coefficient:
                rows[monomial][j] = int(scale * coefficient)
    if not rows:
        return (0, 1, ()) if targets else None

    reduced, denominator, rank = fmpz_mat(list(rows.values())).rref()
    pivots = []
    for i in range(rank):
        pivot = next((j for j in range(n) if reduced[i, j]), None)
        if pivot is None:
            break
        pivots.append(pivot)
    for j in range(n, width):
        if any(reduced[i, j] for i in range(len(pivots), rank)):
            continue
        scale = int(denominator) * scales[j]
        coefficients = [(k, int(reduced[i, j]) * scales[k]) for i, k in enumerate(pivots) if reduced[i, j]]
        common = gcd(scale, *(value for _, value in coefficients))
        return j - n, scale // common, tuple((k, value // common) for k, value in coefficients)
    return None
