"""A selection of 46 and the last six smooth populations at 63."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, gcd

import audit72 as audit
import audit_segment
import balance65
import fan_labels_dense_audit as dense
import middle60
import oval_ends
import population67
import tracks68
from audit_120 import check
from pair_profile import Profile, no_mixed, sites

# One class, pair cutoff, one piece, whole primary, excluded AAB sums.
CAPS = {
    46: (181, 181, 504, 504, 0),
    47: (181, 181, 504, 504, 0),
    48: (181, 181, 516, 516, 0),
    49: (181, 181, 552, 552, 0),
    50: (189, 189, 570, 570, 16),
    51: (198, 189, 552, 576, 106),
}


def need(n, s, total):
    missing = comb(s, 2) - 3 * total
    ell, f = n - s, audit.defect(n)
    return max(
        missing - f + ((ell + 1) // 2 if n % 2 == 0 else 0),
        (missing + ell * (s + 1 - ell) - f + 2) // 3,
    )


@cache
def spare(s, t, q):
    counts = Counter((t - i - j) % q for i, j in combinations(range(s), 2))
    return sorted((v for z, v in counts.items() if z >= s), reverse=True)


def segments(n, m, s):
    k, f = n - m, audit.defect(n)
    end = 3 * (s - 1)
    trivial = (n - s) * (s // 2)
    check(37 <= s <= m and need(n, s, 0) > trivial)
    triples = audit_segment.triples(s)
    multiple = single = 1000
    for q in range(s, end + 1):
        cap = (q + 45) // 8
        occ = [
            u for u in range(s, min(m, q) + 1)
            if (n - u) * (2 * u - n + 1) - f <= 2 * k * cap
        ]
        if not occ:
            continue
        for t in range(min(q, end - q + 1)):
            total = sum(triples[z] for z in range(t, end + 1, q))
            tangents = sum((t - 2 * i) % q < s and (t - 2 * i) % q != i for i in range(s))
            outside = min(k * cap, (k * (q + 39) + tangents) // 8)
            gap = need(n, s, total) - outside - sum(spare(s, t, q)[: max(occ) - s])
            check(gap > 0, n, m, s, q, t, gap)
            multiple = min(multiple, gap)
    for t in range(end // 2 + 1):
        goal = need(n, s, triples[t])
        if goal > trivial:
            continue
        c, d = t - s + 1, 2 * s - 2 - t
        check(0 < c <= d)
        first = end + 1 - t
        extra = max(
            sum(spare(s, t, q)[: m - s]) for q in range(first, max(first, 2 * s - 1) + 1)
        )
        tangents = sum(0 <= t - 2 * i < s and t != 3 * i for i in range(s))
        gap = goal - extra - tangents - middle60.combined(c, d, k)
        check(gap > 0, n, m, s, t, gap)
        single = min(single, gap)
    return multiple, single


@cache
def quota(N, x, cutoff):
    # For an off-curve point with more than cutoff chords, count
    # distinct first and last oval records, for either sum parity.
    large = [(p, q, d) for p, q, d in middle60.options(N, x, 1) if p + q > cutoff]
    check(large and all(p and q > d and p + q == cutoff + 1 for p, q, d in large))
    bound = 0
    for sigma in range(gcd(2, N)):
        left, right, tangents = set(), set(), set()
        mixed = True
        for p, q, d in large:
            for ends in oval_ends.endpoints(N, x, p, q, d):
                pairs = [
                    {
                        (z % N, i, (i + e) % N)
                        for i in range(N) if (2 * i + e + z - sigma) % N == 0
                    }
                    for z, e in ends
                ]
                if all(pairs):
                    mixed &= d > 0
                    left.update(pairs[0])
                    right.update(pairs[1])
                    tangents.update(t for row in pairs for t in row if t[1] == t[2])
        extra = min(len(left), len(right))
        if mixed:
            extra = min(extra, len(tangents))
        bound = max(bound, extra)
    return bound


def split(n, m, s, *, grid=False):
    k, extra = n - m, m - s
    trivial = (n - s) * (s // 2)
    check(need(n, s, 0) > trivial)
    least = 10000
    for N in range((s + 1) // 2, s):
        x = s - N
        tau = min(sum((2 * i + j) % N < x for i in range(N)) for j in (0, 1))
        total = (N * x - tau) // 2
        possible = tracks68.closed(m, s, N, n)
        if grid:
            check(s >= 24)
            possible &= any(
                (n - u) * (2 * u - n + 1) <= audit.defect(n) + 2 * k * ((2 * N + 45) // 8)
                for u in range(s, min(2 * N, m) + 1)
            )
        if possible:
            goal = need(n, s, total + comb(x, 2) // 3)
            ceiling = k * ((2 * N + 45) // 8) + extra * (s // 2)
            check(goal > min(trivial, ceiling), n, m, s, N, "closed")
        goal = need(n, s, total)
        if goal > trivial:
            continue
        check(x >= 4)
        peak = middle60.chords(N, x, 1)
        cap = k * peak + extra * (N // 2)
        if goal <= cap:
            limit = quota(N, x, peak - 1)
            cap -= max(0, k - limit)
        gap = goal - cap
        check(gap > 0, n, m, s, N, gap)
        least = min(least, gap)
    return least


class Prices(Profile):
    pad = 49

    def path_prices(self, length, omit_sums):
        check(not omit_sums and length <= self.pad)
        dense.path_prices(min(self.m, self.pad), self.limit, length)
        for u in range(self.pad + 1, self.m + 1):
            for x in range(8, u - 3):
                y = u - x
                for t in dense.windows(x, y):
                    if not dense.priced(sites(x, y, 1, t), self.limit):
                        no_mixed(self.n, self.m, x, y, t)
                        self.rejected += 1


def primary(n, m, s, row, cls=Prices, *, grid=False):
    one, two, piece, whole, rejected = row
    check(not any(audit.path.full(n, m)))
    caps = audit.labels.capacities(m, audit.path.circle(n))
    budget = audit.path.budget(n, m, 0) // 6
    profile = cls(n, m, caps, budget, piece, whole)
    dense.verify(
        n, m, one, two, piece, s - 1, middle60.chords, profile=profile,
        max_split=s - 1, grid=grid
    )
    check(audit.path.class_costs(caps, budget, one, two, piece) == 16 * whole)
    check(profile.rejected == rejected)
    print("PASS primary", n, m, whole, "profiles", profile.count, "excluded", rejected)
    return whole


def verify(charges):
    n, s = 63, 46
    check([quota(N, s - N, 14) for N in range(26, 29)] == [0, 4, 6])
    high = population67.high(n, 48)
    need_final = population67.demand(n, *balance65.prices()[48, 5])
    for m, row in CAPS.items():
        print("PASS 46 selected", m, segments(n, m, s), split(n, m, s))
        main = primary(n, m, s, row)
        old = main + 9
        if n - m + 9 >= 22:
            old += population67.secondary(n, m, 48, 3, charges)
        check(old < high)
        bill = main + 15 + population67.secondary(n, m, 48, 5, charges)
        check(bill <= F(1185, 2) < need_final)
        print("PASS 63", m, old, bill, "gap", need_final - bill)


if __name__ == "__main__":
    from frontier60 import charges

    verify(charges)
