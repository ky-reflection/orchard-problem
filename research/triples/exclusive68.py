"""Exclusive pairs of two large smooth sets. See polyfan_rim.md."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import isqrt

import audit72 as audit
import fan_labels_dense_audit as dense
import middle60
import oval68
import polyfan_flex_boxes as boxes
import side_boxes
from audit_120 import check

# piece limit for the ordinary cases, two-class size limit
LIMITS = {
    (68, 45): (462, 180),
    (68, 32): (108, 87),
    (68, 31): (102, 80),
    (67, 41): (324, 165),
    (67, 35): (162, 111),
    (63, 36): (186, 119),
    (63, 37): (210, 130),
    (63, 35): (162, 111),
    (63, 34): (150, 105),
}


def price(cells, base):
    while not dense.priced(cells, base):
        base += 6
    return base


def profile(degrees):
    return sum(degrees) // 3, sum(sorted(degrees)[:-9])


@cache
def exceptions(n, m):
    base, S = LIMITS[n, m]
    h = min(m, audit.path.circle(n))
    options = {(base, 0, 0)}
    # A separate ceiling for every circle, full path sum and full split.
    limits = {}
    for kind, z, cells in boxes.domains(h):
        if kind != "circle":
            continue
        N = z[0]
        key = N, 0
        limits[key] = price(tuple(cells), limits.get(key, base))
    for (N, _), M in limits.items():
        if M > base:
            options.add((M, (N * (N - 3) + 5) // 6, 0))
    sums = []
    triples = defaultdict(list)
    for a, b, c in combinations(range(m), 3):
        triples[a + b + c].append((a, b, c))
    for t, rows in triples.items():
        cells = tuple(
            (c, b, a)
            for a, b, c in rows
            if 0 < a and c < m - 1 and min(b - a, c - b) >= 3
        )
        M = price(cells, base)
        if M > base:
            sums.append(t)
            degree = Counter(i for row in rows for i in row)
            options.add((M, *profile([degree[i] for i in range(m)])))
    for x in range(4, m // 2 + 1):
        N = m - x
        M = base
        for parity in (0, 1):
            cells = tuple(
                (i - a, i, i + a)
                for i in range(1, x - 1)
                for a in range(3, N - 2)
                if (i - a) % 2 == parity
            )
            M = price(cells, M)
        if M > base:
            limits[N, x] = M
            for shift in (0, 1):
                deg = [0] * m
                for a, b in combinations(range(N), 2):
                    i = (shift - a - b) % N
                    if i < x:
                        for j in (a, b, N + i):
                            deg[j] += 1
                options.add((M, *profile(deg)))
    # The two-class test must also include the exceptional full sums.
    dense.verify(n, m, 300, S, 1000, m, middle60.chords)
    dense.verify(
        n,
        m,
        300,
        S,
        base,
        m,
        middle60.chords,
        omit_sums=tuple(sums),
        split_prices=limits,
    )
    return sorted(options)


@cache
def cap(m, h, S, M, U):
    one = audit.labels.capacities(m, h)
    return audit.path.class_costs(one, U, one[-1], S, M) // 16


@cache
def offers(n, m):
    _, S = LIMITS[n, m]
    upper = min(audit.path.pure(m), audit.K(n, m)) // 6
    options = exceptions(n, m)
    idx = audit.labels.PRICES.index(48)
    pairs = audit.path.full(n, m)[idx] // 16
    if pairs and m > audit.path.circle(n):
        pairs = min(pairs, oval68.pair(n, m)[idx] // 16)
    ans = [(0, 0, pairs)]
    for u in range(upper + 1):
        h = min(m, audit.path.circle(n), max(12, (3 + isqrt(9 + 24 * u)) // 2))
        # Removing nine points can lose at most nine maximum degrees.
        plain = max(0, 3 * u - 9 * ((m - 1) // 2))
        values = {}
        for M, t, g in options:
            if t <= u:
                b = cap(m, h, S, M, u)
                if m <= 35:
                    check(side_boxes.d.B.prices[0] == 48)
                    b = min(b, side_boxes.bound(m)[0] // 16)
                d = max(g, plain)
                values[d] = max(values.get(d, 0), b)
        for d, b in sorted(values.items()):
            if not any(x <= u and y <= d and z >= b for x, y, z in ans):
                ans.append((u, d, b))
    return ans


def bound(n, m, a):
    k = n - m
    result = []
    for i in range(max(0, a - k), 10):
        U = audit.K(n, m) + 3 * i * (a - i) + i * (i - 1)
        E = (m - 9) * (m - 1) + (a - 9) * (a - 1) + audit.defect(n) - (m - 9) * (a - 9)
        v = max(
            p + q
            for u, d, p in offers(n, m)
            for w, e, q in offers(n, a)
            if 6 * (u + w) <= U and (m + a != n + 9 or 2 * (d + e) <= E)
        )
        result.append(v)
    return max(result)


TARGETS = {
    (63, 36, 36): 402,
    (63, 37, 34): 402,
    (63, 37, 35): 402,
    (67, 41, 35): 540,
    (68, 45, 31): 606,
    (68, 45, 32): 612,
}


def verify(n, m, a, demand):
    # Inclusion-exclusion leaves no further contributing row.
    check(m + a <= n + 9 and n - m - a + 27 < 22)
    check(bound(n, m, a) == TARGETS[n, m, a])
    check(16 * (TARGETS[n, m, a] + 18) < demand(n)[1])
