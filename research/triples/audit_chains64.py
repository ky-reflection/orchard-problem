"""Independent endpoint and short-gap recurrences on 45 ordered ranks."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb

import audit_middle60
import chains64
from audit_120 import check


@cache
def finite(q, s, t, extra=None):
    # Generate all oriented lifts by rotating each actual completed
    # pair. The last position of the last arc lies in [0,q).
    groups = defaultdict(set)
    selected = set(range(s))
    if extra is not None:
        selected.add(extra)
    for i, j in combinations(sorted(selected), 2):
        h = (t - i - j) % q
        if h in selected and h not in (i, j):
            continue
        row = sorted((i, j, h))
        for _ in range(3):
            for shift in (0, -q, -2 * q):
                x, y, z = (u + shift for u in row)
                if -q < x and z < q and z - x < q:
                    groups[x + y + z].add((x, y, z))
            row = row[1:] + [row[0] + q]
    edges = defaultdict(Counter)
    for entries in groups.values():
        # Traverse backwards from the last high endpoint of an arc.
        following = {}
        for x, y, z in sorted(entries, reverse=True):
            ends = Counter({z: 4})
            for (a, b, c), suffix in following.items():
                if a > x and b < y and c > z:
                    step = min(4, a - x + c - z)
                    for h, value in suffix.items():
                        if h - x < q:
                            ends[h] = max(ends[h], step + value)
            following[x, y, z] = ends
            for h, score in ends.items():
                edges[h][x] = max(edges[h][x], score)
    peak = 0
    for right in range(q):
        # Cut immediately after right. Three passes concatenate arcs.
        start = right - q + 1
        row = Counter()
        for _ in range(3):
            after = Counter()
            for end in range(start, right + 1):
                after[end] = after[end - 1]
                for begin, v in edges[end].items():
                    if begin >= start:
                        after[end] = max(after[end], v + row[begin - 1])
            row = after
        peak = max(peak, row[right])
    check((peak + 12) // 4 == chains64.finite(q, s, t, extra), q, s, t, extra, peak)
    return (peak + 12) // 4


def common(t):
    blocked = chains64.HITS[t]
    rows = []
    for i, j in combinations(range(45), 2):
        h = t - i - j
        if h < 0 or h >= 45:
            rows.append(tuple(sorted((i, j, h))))
    # Use the two remaining budgets as arguments, in reverse.
    before = {
        (a, b, c): tuple((u, v, w) for u, v, w in rows if u < a and v > b and w < c)
        for a, b, c in rows
    }

    @cache
    def path(a, b, c, p, r):
        if (b, c) in blocked:
            return -100
        best = 1 if a < 0 else -100
        for x, y, z in before[a, b, c]:
            j = a - x + c - z
            if p >= (j == 2) and r >= (j == 3):
                best = max(best, 1 + path(x, y, z, p - (j == 2), r - (j == 3)))
        return best

    check(max(path(*v, 3, 6) for v in rows if v[2] >= 45) <= 11)


@cache
def peel(d, g):
    prefix = chains64.CUT.get((d, g), ())
    options = []
    for j in range(len(prefix) + 1):
        pending = {
            tuple(sorted((3 * a, 3 * b, 3 * (d - g - a - b) - 2)))
            for a, b in combinations(range(d), 2) if a + b < d and (a, b) not in prefix[:j]
        }
        rounds = 0
        while pending:
            pending = {
                (x, y, z) for x, y, z in pending
                if any(a > x and b < y and c > z for a, b, c in pending)
            }
            rounds += 1
        options.append((rounds, j))
    return options


def shared(t, k):
    d = 88 - t
    best = 0
    for g in range(d + 1):
        prices = []
        for size in (t - 44, d):
            levels = audit_middle60.peel(size, g)
            prices.append([sum(min(z, u) for z in levels) for u in range(k + 1)])
        for r in range(k + 1):
            first = prices[0][r]
            last = min(prices[1][r], min(h * r + cost for h, cost in peel(d, g)))
            both = min(first + last, 13 * r)
            # Marginal allowances, sorted before taking k-r entries.
            single = [(2 * d + 1) // 5] * k
            if d == 27:
                single[6:] = [10] * (k - 6)
            common_prices = [min(2 * g, 11 + (i < len(chains64.HITS[t]))) for i in range(k)]
            best = max(best, both + sum(sorted(single + common_prices, reverse=True)[:k-r]))
    check(best == chains64.shared(45, t, k))
    return best


def verify():
    hist = Counter()
    for t in range(60, 67):
        common(t)
        for m in (45, 46):
            if t < m + 15:
                continue
            k = 64 - m
            big = shared(t, k)
            for q in range(51 if m == 45 else 59, 90):
                free = Counter()
                internal = tangent = 0
                for i, j in combinations(range(45), 2):
                    h = (t - i - j) % q
                    if h >= 45:
                        free[h] += 1
                    elif h in (i, j):
                        tangent += 1
                    else:
                        internal += 1
                check(internal % 3 == 0)
                if internal // 3 > (4092 - 3 * m * k) // 6:
                    continue
                missing = comb(45, 2) - internal
                goal = max(missing - 50, (missing + 19 * 27 - 60 + 2) // 3)
                extra = max(free.values()) if m == 46 else 0
                if q <= 132 - t:
                    cap = finite(q, 45, t)
                    hist[cap] += 1
                    check(k * cap + extra < goal, m, t, q)
                else:
                    check(big + tangent + extra < goal)
    print("PASS reversed three-arc and common-chain bounds", hist)


if __name__ == "__main__":
    verify()
