"""Check the size-44 case from partner counts and all oval subsets."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb

import audit_arc65
import audit_chains64
import audit_exclusive68
import audit_middle60
import audit_middle64
import audit_small64
import fan_labels as labels
from audit_120 import check
from side_boxes_audit import masks


def intervals(cells, base):
    low = 145 if base == 426 else 44
    if len(cells) < low:
        return
    A, B, C = sorted((
        [(w, z) for w, z in masks(axis) if z.bit_count() >= low]
        for axis in zip(*cells)
    ), key=len)
    for a, x in A:
        for b, y in B:
            if (x & y).bit_count() < low:
                continue
            for c, z in C:
                mask = x & y & z
                raw = 6 * mask.bit_count() + 66 - 12 * (a + b + c)
                if mask.bit_count() >= low and raw > base:
                    yield raw, mask


def peaks():
    for t in range(12, 118):
        cells = [(i, j, k) for _, i, j, k in labels.rank(44, t)]
        price = max((v for v, _ in intervals(cells, 426)), default=426)
        if price > 426:
            check(59 <= t <= 70)
            check(price <= (432, 444, 450, 456, 462, 462)[min(t, 129 - t) - 59])
    for n in range(24, 41):
        for t in (0, 1):
            cells = [(i, j // 2, k // 2) for _, i, j, k in labels.split(n, 44 - n, t)]
            for v, _ in intervals(cells, 426):
                check(n <= 28 and v <= (456, 462, 462, 456, 444)[n - 24])
    for cap in (426, 432, 444, 456, 462):
        h = 169 if cap == 426 else 171
        check(audit_exclusive68.prices(44, 33, h, cap, h)[242] == cap)
    print("PASS primary peaks by bitsets and forward class prices")


def exterior(t):
    # Calculate the longest high-to-low chain by traversing it backwards.
    arr = [tuple(sorted((i, j, t - i - j))) for i, j in combinations(range(44), 2)
           if not 0 <= t - i - j < 44]

    @cache
    def before(i, j, k, u, v):
        best = 1 if i < 0 else -100
        for a, b, c in arr:
            if a < i and b > j and c < k:
                if u >= (b - j == 2) and v >= (b - j == 3):
                    best = max(best, 1 + before(a, b, c, u - (b - j == 2), v - (b - j == 3)))
        return best

    common = max(before(a, b, c, 3, 6) for a, b, c in arr if c >= 44)
    check(common <= 11)
    d = 86 - t
    peak = 0
    for g in range(d + 1):
        levels = list(audit_middle60.peel(t - 43, g)) + list(audit_middle60.peel(d, g))
        for separate in range(21):
            total = min(13 * separate, sum(min(j, separate) for j in levels))
            for both in range(21 - separate):
                single = 20 - separate - both
                peak = max(peak, total + both * min(common, 2 * g) + single * ((2 * d + 1) // 5))

    for q in range(44, max(68, 131 - t)):
        pairs = Counter()
        tangent = 0
        for i, j in combinations(range(44), 2):
            last = (t - i - j) % q
            if last in (i, j):
                tangent += 1
            elif last < 44:
                pairs[last] += 1
        used = sum(pairs.values())
        if used > 3 * 242:
            continue
        check(used % 3 == 0)
        bound = 20 * audit_chains64.finite(q, 44, t) if q <= max(66, 129 - t) else peak + tangent
        # Minimize ordinary pairs required by each proposed exterior count.
        for w in range(0 if q < 67 else 6, 191):
            internal = max(0, comb(44, 2) - used - bound)
            cross = 44 * 20 - 2 * (652 - used // 3 - w)
            check(internal + cross > 60, t, q, bound, w)
        if t >= 61 and q >= 67:
            check(sum(sorted(pairs[i] for i in range(44))[:35]) >= 510)
    for z in range(2, 42):
        if (t - z) % 2 or abs(z - (t - z) // 2) < 3:
            continue
        check(abs(t - 3 * z) > 3)
        for period in range(67, 131):
            check((3 * z - t + 3) % period > 6)


def oval(n, t):
    """Count the pairs left after removing the oval part of the intersection.
    On each deleted path point remove its actual surviving neighbourhood.
    """
    x = 44 - n
    goal = 404 if n <= 26 else 390
    left, right = [0] * n, [0] * x
    for j in range(x):
        for i in range(n):
            r = (t - i - j) % n
            if i != r:
                left[i] |= 1 << r
                right[j] |= 1 << i
    total = sum(row.bit_count() for row in right)
    index = (1 << n) - 1
    for k in (0, 2, 6):
        for drop in combinations(range(n), k):
            keep = index ^ sum(1 << i for i in drop)
            # A deleted oval point loses its incident edges within the oval.
            oo = total // 2 - sum(left[i].bit_count() for i in drop)
            oo += sum((left[i] & ~keep).bit_count() for i in drop) // 2
            if oo + (total - x * k) - (9 - k) * (n - k) >= goal:
                continue
            degrees = sorted((row & keep).bit_count() for row in right)
            check(oo + sum(degrees[:x + k - 9]) >= goal)


def secondary():
    for t in range(12, 43):
        ranks = [(i, j, k) for _, i, j, k in labels.rank(29, t)]
        for raw, _ in intervals(ranks, 48):
            check(raw <= 72 and t >= 38)
        if t >= 38:
            rows = [(i, j, t - i - j) for i, j in combinations(range(29), 2) if j < t - i - j < 29]
            deg = Counter(i for row in rows for i in row)
            check(sum(sorted(deg[i] for i in range(29))[:20]) >= 170)
            audit_middle64.minimum(29, rows, 6)
    for N in range(15, 26):
        x = 29 - N
        for t in (0, 1):
            ranks = [(i, j // 2, k // 2) for _, i, j, k in labels.split(N, x, t)]
            for raw, _ in intervals(ranks, 48):
                check(16 <= N <= 20 and raw <= (60 if N == 20 else 72))
            if 16 <= N <= 20:
                rows = [(i, j, N + r) for r in range(x) for i in range(N)
                        for j in [(t - r - i) % N] if i < j]
                deg = Counter(i for row in rows for i in row)
                check(sum(sorted(deg[i] for i in range(29))[:20]) >= 170)
                if N < 20:
                    audit_middle64.minimum(29, rows, 6)
    count = 0
    for x in range(8, 26):
        y = 29 - x
        for t in range(2 * x + y):
            rows = [(i, t - k - i, k) for k in range(y) for i in range(x) if i < t - k - i < x]
            sites = [(a, b, c) for a, b, c in rows if 0 < a and b < x - 1 and b - a >= 3
                     and 0 < c < y - 1]
            for raw, mask in intervals(sites, 48):
                degree = Counter(z for a, b, c in rows for z in (a, b, x + c))
                check(sum(sorted(degree[i] for i in range(29))[:20]) >= 149)
                check(raw <= 60)
                if raw == 60:
                    active = [p for i, p in enumerate(sites) if mask >> i & 1]
                    pivots = [
                        p[2] for p in active if p[1] - p[0] == 4
                        and sum(sum(abs(i - j) for i, j in zip(p, q)) == 2 for q in active) >= 5
                    ]
                    check(len(pivots) <= 2, x, y, t, pivots)
                count += 1
    print("PASS independent short path and deletion checks", count)


def verify():
    audit_small64.verify()
    peaks()
    audit_middle64.minimum(44, [v for v in combinations(range(44), 3) if sum(v) == 59])
    for t in range(60, 65):
        exterior(t)
    for n in range(22, 29):
        for t in range(1 + int(n % 2 == 0)):
            if n <= 23:
                audit_arc65.packing(64, 44, 44, n, t)
            else:
                oval(n, t)
    secondary()
    check(max(441 + 94, 447 + 87, 472 + 63, 459 + 69, 467 + 65, 466 + 69)
          < 264 + 60 * F(96497, 21360))
    print("PASS independent exclusion at (64,44)")


if __name__ == "__main__":
    verify()
