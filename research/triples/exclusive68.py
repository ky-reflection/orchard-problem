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
    (60, 27): (42, 55),
    (60, 28): (48, 60),
    (60, 29): (60, 66),
    (60, 30): (84, 73),
    (60, 31): (102, 80),
    (60, 38): (240, 137),
    (60, 39): (270, 146),
    (60, 40): (306, 156),
    (60, 41): (324, 165),
    (61, 28): (48, 60),
    (61, 29): (60, 66),
    (61, 32): (102, 87),
    (61, 33): (120, 100),
    (61, 34): (144, 103),
    (61, 35): (162, 111),
    (61, 30): (84, 76),
    (61, 31): (102, 80),
    (61, 36): (186, 119),
    (61, 37): (198, 128),
    (61, 38): (222, 137),
    (61, 39): (246, 146),
    (62, 27): (42, 55),
    (62, 28): (48, 60),
    (62, 29): (60, 66),
    (62, 30): (84, 76),
    (62, 31): (90, 80),
    (62, 32): (108, 87),
    (62, 33): (120, 100),
    (62, 34): (144, 103),
    (62, 35): (162, 111),
    (62, 36): (186, 119),
    (62, 37): (216, 128),
    (62, 38): (240, 137),
    (62, 39): (246, 146),
    (62, 40): (270, 156),
    (62, 41): (300, 165),
    (64, 42): (390, 178),
    (64, 43): (390, 190),
    (64, 29): (60, 66),
    (64, 30): (84, 76),
    (64, 31): (102, 80),
    (65, 45): (462, 180),
    (65, 29): (60, 66),
    (68, 48): (582, 199),
    (66, 47): (540, 210),
    (66, 28): (48, 60),
    (66, 27): (42, 56),
    (68, 46): (504, 195),
    (68, 29): (60, 66),
    (68, 30): (84, 76),
    (67, 43): (360, 190),
    (67, 32): (108, 87),
    (63, 38): (240, 140),
    (63, 39): (240, 149),
    (63, 31): (102, 80),
    (63, 32): (108, 87),
    (63, 33): (120, 100),
    (67, 31): (102, 80),
    (68, 45): (462, 180),
    (68, 32): (108, 87),
    (68, 31): (102, 80),
    (66, 46): (504, 195),
    (66, 29): (60, 66),
    (67, 42): (336, 178),
    (67, 34): (144, 105),
    (67, 33): (120, 100),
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


def models(m, base):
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
            degree = Counter(i for row in rows for i in row)
            yield "rank", t, M, *profile([degree[i] for i in range(m)])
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
            for shift in (0, 1):
                deg = [0] * m
                for a, b in combinations(range(N), 2):
                    i = (shift - a - b) % N
                    if i < x:
                        for j in (a, b, N + i):
                            deg[j] += 1
                yield "split", (N, x), M, *profile(deg)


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
    aab_limits = ()
    if (n, m) == (63, 39):
        # Paths of combined size <=38 also fit the padded size-38 test.
        # Thus every exception below uses all 39 points.
        dense.path_prices(38, base, 0)
        aab_limits = tuple(
            ((x, 39 - x, t), 246) for x, t in ((24, 30), (25, 30), (25, 31))
        )
        for (x, y, t), M in aab_limits:
            deg = Counter(
                i
                for a, b in combinations(range(x), 2)
                if 0 <= t - a - b < y
                for i in (a, b, x + t - a - b)
            )
            options.add((M, *profile([deg[i] for i in range(m)])))
    length = m - int((n, m) in ((67, 42), (67, 43), (63, 39), (62, 39),
                                 (61, 37), (62, 40), (62, 31), (61, 38), (61, 32),
                                 (62, 41), (61, 39)))
    for size in range(length, m + 1):
        for kind, label, M, t, g in models(size, base):
            if kind == "split":
                limits[label] = M
            options.add((M, t, g))
    # The two-class test must also include the exceptional full sums.
    dense.verify(n, m, 300, S, 1000, m, middle60.chords)
    dense.verify(
        n,
        m,
        300,
        S,
        base,
        length,
        middle60.chords,
        # Every rank sum at length through m was checked separately
        # above. The dense verifier still checks all shorter paths.
        omit_sums=tuple(range(3 * m)),
        split_prices=limits,
        aab_limits=aab_limits,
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
    ans = []
    if pairs:
        # Every pair on the oval completes on the pseudoline grid.
        N = m // 2
        t = N * (N - 1) // 2
        if t <= upper:
            ans.append((t, 3 * t - 9 * (N - 1), pairs))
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


# Use the stronger price at lambda=2 only if all other sets have size <=19.
DOUBLE_TARGETS = {
    (63, 38, 33): 420,
    (63, 38, 34): 420,
    (63, 39, 32): 414,
    (63, 39, 33): 420,
    (67, 43, 32): 546,
    (67, 43, 33): 546,
}


TARGETS = {
    (63, 39, 31): 396,
    (63, 36, 36): 396,
    (63, 37, 34): 402,
    (63, 37, 35): 402,
    (66, 46, 28): 600,
    (67, 43, 31): 528,
    (68, 46, 29): 612,
    (67, 42, 33): 534,
    (67, 42, 34): 540,
    (67, 41, 35): 540,
    (68, 45, 31): 606,
    (68, 45, 32): 612,
}


def verify(n, m, a, demand):
    # Inclusion-exclusion leaves no further contributing row.
    check(m + a <= n + 9 and n - m - a + 27 < 22)
    check(bound(n, m, a) == TARGETS[n, m, a])
    check(16 * (TARGETS[n, m, a] + 18) < demand(n)[1])
