"""Exact middle cases below 72. See middle60.md."""

from collections import Counter
from functools import cache
from itertools import combinations

import audit72 as audit
import audit_segment
import deep_cut_base
import fan_labels_dense_audit as dense
import oval_ends
from audit_120 import check
from pair_profile import Profile

# (n, m) -> AAA length, one class, two classes, one piece.
ROWS = {
    (69, 51): (50, 242, 224, 750),
    (69, 52): (50, 242, 236, 762),
    (69, 53): (50, 242, 246, 762),
    (69, 54): (50, 242, 246, 762),
    (69, 55): (50, 242, 245, 792),
    (70, 53): (50, 231, 228, 714),
    (71, 51): (51, 242, 224, 744),
    (71, 52): (51, 242, 236, 762),
    (71, 53): (51, 242, 246, 762),
    (71, 54): (51, 245, 246, 762),
    (71, 55): (51, 245, 248, 792),
    (71, 56): (51, 245, 245, 810),
}
TARGETS = {(70, 53): 714, (71, 54): 792, (71, 55): 804, (71, 56): 810}


@cache
def layers(c, g):
    # Minus the middle coordinate turns the three strict comparisons
    # into the product order. Twice the fractional part is coded by 1.
    points = []
    for i, j in combinations(range(c), 2):
        if i + j < c:
            x, y, z = sorted((2 * i, 2 * j, 2 * (c - g - i - j) - 1))
            points.append((x, -y, z))
    levels = {}
    for x, y, z in sorted(points):
        levels[x, y, z] = 1 + max(
            (r for (a, b, d), r in levels.items() if a < x and b < y and d < z),
            default=0,
        )
    check(len(levels) == len(points))
    return tuple(Counter(levels.values()).values())


@cache
def combined(c, d, k):
    s = c + d + 1
    other = max((2 * d + 1) // 5, (s + 18) // 5)
    best = 0
    for g in range(d + 1):
        counts = layers(c, g) + layers(d, g)
        for r in range(k + 1):
            separate = min(r * ((s + 9) // 4), sum(min(r, h) for h in counts))
            best = max(best, (k - r) * other + separate)
    return best


def options(N, x, paths):
    # q includes d mixed tangencies. No slope test when p = 0.
    for d in range(3):
        for q in range(d, min(N - x + d, (N + d) // 2) + 1):
            yield 0, q, d
            for p in range(1, (x - d) // 2 + 1):
                if 3 * p + q > N + 6 or 3 * p + 8 * q > 2 * N + 27 + d:
                    continue
                if 4 * q > N + 4 + d or 5 * q > N + 9 + d or 6 * q > N + 18 + d:
                    continue
                if paths == 1 and q > d:
                    if 3 * p + d > x + 6 or 8 * q > 2 * N - x + 21 + 6 * d:
                        continue
                yield p, q, d


@cache
def chords(N, x, paths):
    return max(p + q for p, q, _ in options(N, x, paths))


def secondaries(n, m, charges):
    k = n - m
    prices = {a: charges(n, a, audit.path.pure(a))[1] for a in range(22, k + 10)}
    best = max(prices.values())
    # At least 13 points outside the primary per contributing row.
    # Use the balanced pair count separately inside and outside.
    for q in range(2, 101):
        limit = k + 5
        if limit < 22:
            return best
        check(9 * k <= 13 * m)
        pairs = sum(i // m for i in range(9 * q)) + sum(i // k for i in range(13 * q))
        if pairs > 9 * q * (q - 1) // 2:
            return best
        # Maximize over the sum of the sizes in excess of 22.
        dp = [0]
        for _ in range(q):
            dp = [
                max(
                    dp[z - t] + prices[22 + t]
                    for t in range(limit - 21)
                    if 0 <= z - t < len(dp)
                )
                for z in range(len(dp) + limit - 22)
            ]
        for z, amount in enumerate(dp):
            if pairs > 9 * q * (q - 1) // 2:
                break
            best = max(best, amount)
            pairs += (13 * q + z) // k
    raise ArithmeticError((n, m))


def verify(demand, charges):
    stats = Counter()
    audit_segment.transitions()
    for (n, m), (length, single, pair, limit) in ROWS.items():
        if m > length:
            audit_segment.verify(n, m, length + 1, stats, combined)
        check(not any(audit.path.full(n, m)))
        w = 0
        if (n, m) == (71, 56):
            w = 117
            deep_cut_base.audit_rows([(n, m, n - m, w, 20, 53, 1)])
        budget = audit.path.budget(n, m, w) // 6
        one = audit.labels.capacities(m, audit.path.circle(n))
        target = TARGETS.get((n, m))
        profile = Profile(n, m, one, budget, limit, target) if target else None
        omitted = sums = ()
        if (n, m) == (71, 51):
            omitted = oval_ends.exclude(options)
            sums = oval_ends.central_sums(combined)
        dense.verify(n, m, single, pair, limit, length, chords, profile, omitted, sums)
        primary = audit.path.class_costs(one, budget, single, pair, limit)
        if profile:
            print(
                "profiles",
                profile.count,
                "two only",
                profile.two,
                "AAB exclusions",
                profile.rejected,
            )
            primary = max(primary, 16 * target)
        other = secondaries(n, m, charges)
        gap = demand(n)[1] - primary - 144 - other
        check(gap > 0, n, m, primary, other, gap)
        print(
            "PASS middle", n, m, primary / 16, other / 16, "gap", gap / 16, flush=True
        )
    print("PASS segments", dict(stats))
