"""Consecutive triples in a real pencil at 64. See chains64.md."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations

import audit72 as audit
import audit_segment
import fan_labels_dense_audit as dense
import middle60
import selection63 as sel
from audit_120 import check

# High-list pairs to set aside before bounding chain length. Each
# prefix ending at the first height drop can be charged separately.
CUT = {
    (27, 1): (
        (0, 11), (4, 18), (1, 8), (0, 13), (0, 12), (1, 11), (1, 12), (12, 14),
        (11, 15), (0, 14), (10, 16), (12, 13), (1, 13), (1, 10), (0, 8), (2, 10),
    ),
    (27, 2): (
        (0, 11), (12, 14), (4, 17), (1, 8), (0, 12), (0, 8), (12, 13), (3, 19),
        (0, 13), (11, 14), (1, 5), (0, 9), (2, 9), (1, 10), (2, 10),
    ),
    (27, 3): (
        (12, 13), (12, 14), (0, 10), (1, 9), (0, 8), (3, 18), (4, 16),
        (2, 6), (11, 15), (1, 5), (1, 7), (1, 10), (1, 11), (0, 5),
    ),
    (28, 1): ((13, 14), (0, 13), (0, 11), (4, 19), (1, 8), (0, 14), (0, 12), (1, 11), (2, 10)),
    (28, 2): ((13, 14), (0, 11), (4, 18), (12, 15), (1, 8), (0, 13), (0, 12), (1, 11), (0, 8), (1, 12)),
    (28, 3): ((0, 8), (0, 11), (13, 14), (4, 17), (12, 14), (1, 8), (0, 7), (0, 12)),
}
# Every length-12 common chain uses at least one of these high pairs.
HITS = {
    60: ((36, 37), (37, 38)),
    61: ((37, 38), (36, 37)),
    62: ((37, 38),),
    63: ((37, 38), (38, 39)),
    64: ((37, 38), (38, 39)),
    65: ((38, 39), (37, 38)),
    66: ((38, 39),),
}


@cache
def finite(q, s, t, extra=None):
    """Price up to three disjoint arcs. A cost-j gap adds min(4,j)."""
    groups = defaultdict(list)
    for a in range(2 * q):
        for b in range(a, min(a + q, 2 * q)):
            c = b + (t - a - 2 * b) % q
            if c < min(a + q, 2 * q) and len(
                {i % q for i in (a, b, c) if i % q < s or i % q == extra}
            ) == 2:
                groups[a + b + c].append((a, b, c))

    arcs = defaultdict(Counter)
    for rows in groups.values():
        states = {}
        for a, b, c in rows:
            current = Counter({a: 4}) if a < q else Counter()
            for (x, y, z), costs in states.items():
                if x < a and b < y and z < c:
                    step = min(4, y - b)
                    for start, score in costs.items():
                        if c < start + q:
                            current[start] = max(current[start], score + step)
            states[a, b, c] = current
            for start, score in current.items():
                arcs[start][c] = max(arcs[start][c], score)

    @cache
    def extra(left, right, count):
        if left >= min(q, right) or not count:
            return 0
        best = extra(left + 1, right, count)
        for last, points in arcs[left].items():
            if last < right:
                best = max(best, points + extra(last + 1, right, count - 1))
        return best

    peak = max(
        (w + extra(c + 1, a + q, 2) for a in range(q) for c, w in arcs[a].items()),
        default=0,
    )
    return (peak + 2 * 3 + 6) // 4


@cache
def common(s, t, omit):
    """On a common interval use the unwrapped literal sum, even on a circle."""
    rows = []
    for i, j in combinations(range(s), 2):
        h = t - i - j
        if (h < 0 or h >= s) and (i, j) not in omit:
            rows.append(tuple(sorted((i, j, h))))
    states = {}
    best = 0
    for a, b, c in sorted(rows):
        current = Counter({(0, 0): 1}) if a < 0 else Counter()
        for (x, y, z), costs in states.items():
            if not (x < a and b < y and z < c):
                continue
            for (p, r), count in costs.items():
                u, v = p + (y - b == 2), r + (y - b == 3)
                if u <= 3 and v <= 6:
                    current[u, v] = max(current[u, v], count + 1)
        states[a, b, c] = current
        if c >= s and current:
            best = max(best, max(current.values()))
    return best


@cache
def cuts(d, g):
    if (d, g) not in CUT:
        return ()
    pairs = CUT[d, g]
    check(len(set(pairs)) == len(pairs) and all(0 <= i < j and i + j < d for i, j in pairs))
    bounds = []
    for r in range(1, len(pairs) + 1):
        rows = []
        for i, j in combinations(range(d), 2):
            if i + j < d and (i, j) not in pairs[:r]:
                a, b, c = sorted((2 * i, 2 * j, 2 * (d - g - i - j) - 1))
                rows.append((a, -b, c))
        depth = {}
        for a, b, c in sorted(rows):
            depth[a, b, c] = 1 + max(
                (w for (x, y, z), w in depth.items() if x < a and y < b and z < c),
                default=0,
            )
        bounds.append((r, max(depth.values())))
    return tuple(bounds)


def shared(s, t, k):
    c, d = t - s + 1, 2 * s - 2 - t
    check(s == 45 and 0 < c <= d)
    check(common(s, t, ()) == 12 and common(s, t, HITS[t]) <= 11)
    one = (2 * d + 1) // 5
    if d == 27:
        check(one == 11 and c == 17)
        check(sum(range(22)) == sum(range(16, 27)))
    best = 0
    for g in range(d + 1):
        for a in range(k + 1):
            low = sum(min(a, w) for w in middle60.layers(c, g))
            high = sum(min(a, w) for w in middle60.layers(d, g))
            for r, h in cuts(d, g):
                high = min(high, r + a * h)
            sep = min(13 * a, low + high)
            for b in range(k - a + 1):
                both = min(2 * g * b, 12 * b, 11 * b + len(HITS[t]))
                u = k - a - b
                single = u * one - (max(0, u - 6) if d == 27 else 0)
                best = max(best, sep + both + single)
    return best


def gaps(m, t):
    n, s, k = 64, 45, 64 - m
    order = dense.lower_order(n, m, s)
    first = 133 - t
    counts = audit_segment.triples(s)
    values = []
    for q in range(order, first):
        T = sum(counts[i] for i in range(t % q, 133, q))
        if 6 * T > audit.K(n, m):
            continue
        check(q < 88)
        goal = sel.need(n, s, T)
        cap = k * finite(q, s, t) + sum(sel.spare(s, t, q)[:m - s])
        values.append(goal - cap)
    smooth = max(sum(sel.spare(s, t, q)[:m - s]) for q in range(first, 90))
    tangents = sum(0 <= t - 2 * i < s and 3 * i != t for i in range(s))
    gap = sel.need(n, s, counts[t]) - smooth - tangents - shared(s, t, k)
    return min(values), gap


def verify():
    for m in (45, 46):
        results = [gaps(m, t) for t in range(m + 15, 67)]
        check(all(min(row) > 0 for row in results), m, results)
        print("PASS small and large orders on 45", m, results)


if __name__ == "__main__":
    verify()
