"""Prices for complete grids, large circles and the last secondary. See oval68.md."""

from functools import cache
from itertools import combinations
from math import isqrt

import audit72 as audit
import fan_labels_dense_audit as dense
import middle60
import polyfan_flex_boxes as boxes
from audit_120 import check


@cache
def pair(n, m):
    N = m // 2
    check(
        m == 2 * N and m > audit.path.circle(n) and N * (N - 1) // 2 > audit.defect(n)
    )
    # One exterior projection blocks two eligible partners at each
    # of at least N-6 oval pivots. Count unordered pairs only once.
    cap = N * (N - 5) // 2 - (N - 6)
    one = audit.labels.strip(N)
    return audit.curve.amounts(one, cap, -1)


@cache
def ordinary(n, m, U):
    h = min(m, audit.path.circle(n), (3 + isqrt(9 + 4 * U)) // 2)
    full = audit.path.pure(m) // 6
    return audit.curve.amounts(
        audit.labels.capacities(m, max(12, h)), full, min(U // 6, full)
    )


def classes(one, budget, S, p):
    # Remove one piece at a time, then one whole class. Sixteenths.
    J = [0] * 8 + [
        next(j for j, v in enumerate(one, 6) if v >= a) for a in range(8, one[-1] + 1)
    ]
    fees = [0]
    opts = []
    for v in range(1, len(J)):
        fees.append(
            min(
                (fees[v - x] + 672 + 4 * p * (J[x] - 9) for x in range(8, v + 1)),
                default=10**7,
            )
        )
        if fees[v] < 96 * v:
            opts.append((v, v + J[v] + 3, 96 * v - fees[v]))

    @cache
    def best(a, z):
        return max(
            (
                cost + best(min(v, S - v), z - w)
                for v, w, cost in opts
                if v <= a and w <= z
            ),
            default=0,
        )

    answer = best(one[-1], budget)
    if p == 48:
        check(answer == audit.path.class_costs(one, budget, one[-1], S))
    return answer


@cache
def circle36(p, r):
    # A circle of 35 on a cubic of size 36 leaves just one spare.
    # The cut on the circle can pay for at most one ordinary pair.
    idx = audit.labels.PRICES.index(p)
    grid = audit.labels.capacities(35, 35, True)
    big = audit.curve.amounts(grid, grid[-1], -1)[idx] + 8 * r
    dense36()
    one = audit.labels.capacities(36, 34)
    other = max(classes(one, audit.K(67, 36) // 6, 119, p), pair(67, 36)[idx]) + 48 * r
    return max(big, other)


@cache
def dense36():
    triples = [0] * 35
    for i, j, k in combinations(range(35), 3):
        triples[(i + j + k) % 35] += 1
    check(0 <= audit.K(67, 35) - 6 * min(triples) < 6)
    dense.verify(67, 36, 136, 119, 600, 36, middle60.chords)


@cache
def forty():
    # The only possible 324 pieces use these four sums or two splits.
    sums = tuple(range(57, 61))
    splits = {(23, 17): 324, (24, 16): 324}
    dense.verify(67, 40, 136, 156, 324, 40, middle60.chords, split_prices=splits)
    dense.verify(
        67, 40, 136, 156, 318, 40, middle60.chords, omit_sums=sums, split_prices=splits
    )
    one = audit.labels.capacities(40, 35)
    for M in (318, 324):
        check(audit.path.class_costs(one, audit.K(67, 40) // 6, 136, 156, M) <= 16 * M)
    check(pair(67, 40)[audit.labels.PRICES.index(48)] <= 16 * 318)
    # The flex at t/3 cannot occur with e and x this far apart.
    for t in sums:
        for x in range(2, 38):
            if abs(3 * x - t) <= 3:
                for e in range(3, 37):
                    if abs(e - x) >= 3:
                        check(0 < abs(x + 2 * e - t) < 40)
    check(all(3 * (x - 3) < 2 * N for N, x in splits))
    return 16 * max(318 + 9, 324 + 6)


def refine(n, m, U, prices, columns):
    if (n, m) == (63, 34):
        return tuple(
            min(v, small34(p) + 48 * r)
            for v, (p, r) in zip(prices, columns, strict=True)
        )
    if (n, m) == (67, 36):
        return tuple(
            min(v, circle36(p, r)) for v, (p, r) in zip(prices, columns, strict=True)
        )
    if n not in (66, 67, 68) or m % 2 or m <= audit.path.circle(n):
        return prices
    v = ordinary(n, m, U)
    w = pair(n, m)
    result = []
    for old, (p, r) in zip(prices, columns, strict=True):
        idx = audit.labels.PRICES.index(p)
        z = min(old, max(v[idx], w[idx]) + 48 * r)
        if (n, m, p, r) == (67, 40, 48, 3):
            z = min(z, forty())
        result.append(z)
    return tuple(result)


@cache
def small34(p):
    if p == 48:
        dense.verify(63, 34, 109, 103, 500, 34, middle60.chords)
    one = audit.labels.capacities(34, 33)
    return max(
        classes(one, audit.K(63, 34) // 6, 103, p),
        pair(63, 34)[audit.labels.PRICES.index(p)],
    )


@cache
def no_circle(n, a, h):
    S = {30: 75, 33: 94}[a]
    M = {30: 84, 33: 150 if h == 32 else 144}[a]
    dense.verify(n, a, 120, S, 500, a, middle60.chords)
    for kind, z, cells in boxes.domains(a):
        if kind == "pair" or (kind == "circle" and z[0] > h):
            continue
        check(dense.priced(tuple(cells), M), n, a, h, kind, z)
    one = audit.labels.capacities(a, h)
    cost = audit.path.class_costs(one, audit.path.pure(a) // 6, one[-1], S, M)
    return max(cost, audit.path.full(n, a)[audit.labels.PRICES.index(48)]) + 144


def joint(n, m, a, u, demand, charges):
    k = n - m
    check(a == k + 9 and (n, m) in ((66, 45), (68, 44)))
    U = min(audit.path.pure(a), audit.K(n, m) + 27 * k + 72 - 6 * u)
    primary = charges(n, m, 6 * u)[1]
    secondary = charges(n, a, U)[1]
    if (m - 9) * k > m * (m - 1) - 6 * u + 2 * k + audit.defect(n):
        h = a - 1
        if a == 33 and h * (h - 3) > U:
            h -= 1
        secondary = min(secondary, no_circle(n, a, h))
    return primary + secondary < demand(n)[1]
