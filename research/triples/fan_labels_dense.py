"""Dense classes at price 12. See fan-labels-dense.md.

The caller supplies an upper length for a path carrying an AAA class.
No complete-pair mixed class is included. All prices here use real
units 6v - 12j + 66 rather than sixteenths.
"""

from collections import Counter
from functools import cache
from itertools import combinations
from math import isqrt

import fan_labels as labels
import path_bounds as g


def defects(n):
    return n - 4 - 2 * (n % 3 == 0)


@cache
def rank_rows(x, y):
    """Count all nominal pairs and incidences of nominal triples by rank."""
    points = [(0, i) for i in range(x)] + [(1, i) for i in range(y)]
    pairs, triples = Counter(), {}
    for (a, i), (b, j) in combinations(points, 2):
        pairs[a + b, i + j] += 1
    for i, j, k in combinations(range(x + y), 3):
        a, b, c = points[i], points[j], points[k]
        key = a[0] + b[0] + c[0], a[1] + b[1] + c[1]
        if key not in triples:
            triples[key] = [0] * (x + y)
        row = triples[key]
        for r in (i, j, k):
            row[r] += 2
    return pairs, triples


@cache
def minimum_order(n, m, u):
    """Closed coset containing at least u selected originals, threshold 4."""
    k = n - m
    g.check(24 <= u <= m < n)
    return min(
        max(t, 8 * (((n - t) * (2 * t - n + 1) - defects(n) + 2 * k - 1) // (2 * k)) - 48)
        for t in range(u, m + 1)
    )


def compatible(n, m, x, y, a, i, b, j):
    """Two different multiplicities a<b, at literal rank sums i,j."""
    d, q = b - a, i - j
    if d == 1 and -y < q < x:
        return False
    u = x + y
    if u < 24:
        return True
    H = minimum_order(n, m, u)

    def possible(count, shift):
        det = d * shift + count * q
        if det:
            return abs(det) >= H
        return not (count % d and -y < q // 2 < x)

    pairs, triples = rank_rows(x, y)
    partners = [0] * u
    for (p, t), row in triples.items():
        if possible(p - a, t - i):
            for k, value in enumerate(row):
                partners[k] += value
    r = n - u
    need = sum(max(0, u - 1 - r - z) for z in partners)
    if u == m or need > 2 * defects(n):
        return need <= 2 * defects(n)

    # A pair with a known completion on either path cannot use a third
    # distinct smooth point elsewhere on the cubic, even at a tangency.
    available = [
        (p, t, v) for (p, t), v in pairs.items()
        if not ((p == a and 0 <= i - t < x) or (p == a - 1 and 0 <= i - t < y)
                or (p == b and 0 <= j - t < x) or (p == b - 1 and 0 <= j - t < y))
    ]
    best = max(
        (sum(w for p, t, w in available if possible(p - k, t - l)) for k, l, _ in available),
        default=0,
    )
    need += 2 * (m - u) * max(0, u - r + 1 - 2 * best)
    return need <= 2 * defects(n)


def second_lift(n, m, x, y):
    """Lower bound on a finite step order for two AAB classes."""
    u = x + y
    start = max(x, y) + int(m == u)
    if y * (y - 1 - (n - u)) <= 2 * defects(n):
        return start
    return next(h for h in range(start, u + 1) if h >= u - 1 or g.possible(n, m, u, 2 * h))


def path_pair(n, m, aaa, base):
    best = base
    for x in range(8, m - 3):
        for y in range(4, m - x + 1):
            mixed = g.windows(x, y)
            gap = second_lift(n, m, x, y)
            for i, v in enumerate(mixed):
                if v >= 3:
                    w = max(mixed[i + gap:], default=0)
                    if w >= 3:
                        best = max(best, v + w)
            for a, b, left, right in (
                (0, 1, g.same(x), mixed),
                (1, 2, mixed, g.windows(y, x)),
                (1, 3, mixed, g.same(y)),
            ):
                if (a == 0 and not 12 <= x <= aaa) or (b == 3 and not 12 <= y <= aaa):
                    continue
                high = max(right)
                for i, v in enumerate(left):
                    if v < 3 or v + high <= best:
                        continue
                    for j, w in enumerate(right):
                        if w >= 3 and v + w > best and compatible(n, m, x, y, a, i, b, j):
                            best = v + w
    return best


def split_pair(n, m):
    """One split with PPP or with a second split at the same step."""
    best = 0
    f = defects(n)
    for N in range(8, m - 3):
        for x in range(4, min(N, m - N) + 1):
            if not g.allowed(n, m, N, x):
                continue
            L, v = N + x, g.spl(N, x)
            s = m - L
            closed = g.possible(n, m, L, 2 * N)
            # Three old, two fresh or three fresh entries.
            if closed:
                best = max(best, v + g.samebound(x))
            fresh = min(s, N + 2 - x)
            if fresh >= 8:
                best = max(best, v + g.rep(fresh))
            # Two old entries and one fresh entry.
            y = min(s, N + 1 - x)
            if not closed and N > n - m:
                D = L * (L - 1) // 2 - 3 * ((N * x - x + 1) // 2)
                M = max((N + 2) // 2, (2 * N + x + 21) // 6)
                W = (n - m) * M + s * (N // 2)
                y = min(y, (f - max(0, D - W)) // (N - n + m))
            if x >= 8 and y >= 4:
                best = max(best, v + g.mixed(x, y))

        # Two splits on the same oval. Here x is the total length of
        # the two different pseudoline paths.
        for x in range(8, min(N, m - N) + 1):
            L = N + x
            k = n - L
            D = L * (L - 1) // 2 - 3 * ((N * x - x + 2) // 2)
            M = max((N + 2) // 2, (7 * N + 54) // 15)
            W = (n - m) * M + (m - L) * (N // 2)
            if g.possible(n, m, L, 2 * N) or D + L * k - k * (k - 1) - f <= 3 * W:
                best = max(best, ((x - 4) * (N - 5) + 2) // 2)
    return best


@cache
def dense_caps(n, m, aaa=None):
    """Single and combined upper bounds A,S in vertices."""
    if aaa is None:
        aaa = m
    A, S = g.caps(n, m, aaa)
    if S <= 278:
        return A, S
    _, F, rows = g.crit(n, m, S=278)
    replaced = {"AAA+AAB", "AAB+AAB/ABB", "AAB+BBB", "split+PPP", "split+split"}
    base = max(2 * F - 2, split_pair(n, m))
    for tag, row in rows.items():
        if tag not in replaced and ("+" in tag or tag == "foreign"):
            base = max(base, row[0])
    return A, min(S, path_pair(n, m, aaa, base))

@cache
def iso(v):
    """Monotone fee bound for a piece on at most v sites."""
    return max((6 * i - 12 * (isqrt(12 * i - 4) + 1) + 66 for i in range(8, v + 1)), default=0)


def matching(rows):
    """Match each row to at most one of the two slots at each of its labels."""
    if iso(len(rows)) <= 864:
        return 864
    owner = {}

    def augment(i, seen):
        for axis, value in enumerate(rows[i]):
            for copy in (0, 1):
                key = axis, value, copy
                if key in seen:
                    continue
                seen.add(key)
                if key not in owner or augment(owner[key], seen):
                    owner[key] = i
                    return True
        return False

    for i in range(len(rows)):
        augment(i, set())
    g.check(len(set(owner.values())) == len(owner))
    for (axis, value, copy), i in owner.items():
        g.check(0 <= axis < 3 and copy in (0, 1) and rows[i][axis] == value)
    return 66 + 6 * (len(rows) - len(owner))


@cache
def rank_peak(m):
    return max(
        matching([row[1:] for row in labels.rank(m, t)])
        for t in range(12, 3 * (m - 1) // 2 + 1)
    )


@cache
def repeated_peak(m):
    best = 864
    for x in range(8, m - 3):
        y = m - x
        for t, size in enumerate(g.windows(x, y)):
            if 2 * t > 2 * (x - 1) + y - 1 or iso(size) <= best:
                continue
            rows = [
                (i, j, t - i - j) for i in range(1, x - 1)
                for j in range(i + 3, x - 1) if 1 <= t - i - j <= y - 2
            ]
            g.check(len(rows) == size)
            best = max(best, matching(rows))
    return best


@cache
def split_peak(N, x):
    return max(
        matching([row[1:] for row in labels.split(N, x, r)]) for r in (0, 1)
    )


@cache
def piece_peak(n, m, aaa=None):
    """Upper bound M on 6v-12j+66 of one piece before the per-cubic fee."""
    if aaa is None:
        aaa = m
    g.check(12 <= aaa and 24 <= m < n)
    _, _, rows = g.crit(n, m)
    best = max(864, rank_peak(min(m, aaa)), repeated_peak(m))
    for kind in ("circle", "repeat", "separate", "ABC"):
        best = max(best, iso(rows.get(kind, (0,))[0]))
    for N in range(8, m - 3):
        for x in range(4, min(m - N, N) + 1):
            if iso(g.spl(N, x)) > best and g.allowed(n, m, N, x):
                best = max(best, split_peak(N, x))
    return best

# At each n the entries (A,S,M) start at the indicated m.
# Each is conditional on a path length at most 53 for a single AAA class.
TABLE = {
    72: (54, ((265, 258, 864), (265, 268, 864), (265, 278, 864))),
    73: (52, (
        (253, 236, 864), (265, 246, 864), (265, 258, 864), (265, 268, 864),
        (265, 280, 864), (265, 280, 882), (265, 278, 930),
    )),
    74: (53, (
        (265, 246, 864), (276, 258, 912), (276, 268, 906),
        (266, 280, 894), (266, 291, 894), (266, 290, 930),
    )),
}


def verify():
    count = 0
    for n, (first, targets) in TABLE.items():
        for m, expected in enumerate(targets, first):
            row = (*dense_caps(n, m, 53), piece_peak(n, m, 53))
            g.check(row == expected, n, m, row, expected)
            count += 1
    print("PASS dense-class bounds and piece prices in", count, "rows")


if __name__ == "__main__":
    verify()
