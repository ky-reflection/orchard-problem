"""Flex phases, ordered partitions and reverse interval checks at 42."""

from functools import cache
from math import isqrt
from itertools import combinations

import audit_slope61
import audit_tiers61
import audit_pivots62 as alt
from audit_120 import check


@cache
def count(m, kind, t, pivots):
    if m != 42 or kind != "split" or t < 17:
        return alt.marks(m, kind, t, pivots)
    n = m - t
    # A phase at any occupied rank would put a triple sum on the grid.
    best = 0
    for phase in range(1, 2 * n):
        if phase % 2 == 0:
            continue
        eligible = [i for i in pivots if 2 <= i < t - 2]
        best = max(
            best,
            sum(
                any(abs(f - 6 * z) < 6 for z in eligible)
                for f in range(phase, 6 * n, 2 * n)
            ),
        )
    return best


def intervals():
    for m in (28, 29):
        audit_slope61.windows(
            m, slope=260, unit=120, target=lambda k, t: 1340, minimum=43
        )

    def limit(k, t):
        if k == "path":
            return 20 * (367 if t >= 56 else 351 if t >= 54 else 340)
        return 20 * (367 if t >= 15 else 351 if t == 14 else 340)

    for slope, target in [(260, limit), (270, lambda k, t: 7010)]:
        audit_slope61.windows(
            42, slope=slope, unit=120, target=target, minimum=100, marks=count
        )
    for k, t, cells in alt.domains(42):
        for pts, j in alt.outer64.corners(cells, 119):
            if j < 43:
                check(j >= 39 and len(pts) < (124, 128, 132, 136)[j - 39])
    print("PASS width ceilings")


def closed():
    for x in range(17, 22):
        n = 42 - x
        for a in range(n):
            mixed = sum(
                sum((a - i - 2 * j) % n != 0 for j in range(n)) // 2 for i in range(x)
            )
            for b in range(n):
                extra = sum(
                    (i + j + k) % n == b for i, j, k in combinations(range(x), 3)
                )
                check(mixed + extra > 220)
    print("PASS all split residues")


def several():
    def j(v):
        return 1 + isqrt(12 * v - 4)

    def w(v):
        return max(
            j(v),
            18 if v == 21 else 0,
            39 + sum(v >= b for b in (124, 128, 132, 136)) if v >= 119 else 0,
        )

    for p in (26, 27):
        states = {(0, 0): 0}
        for v in range(21, 154):
            cost = 12 * v - p * (w(v) - 9) - 84
            for s in range(154 - v):
                for pieces in range(3):
                    if (s, pieces) not in states:
                        continue
                    key = s + v, min(2, pieces + 1)
                    states[key] = max(states.get(key, -10000), cost + states[s, pieces])
        whole = {(0, 0): 0}
        for (s, r), price in states.items():
            if not r:
                continue
            spend = s + j(s) + 3
            for u in range(221 - spend):
                for t in range(3):
                    if (u, t) not in whole:
                        continue
                    key = u + spend, min(2, r + t)
                    whole[key] = max(whole.get(key, -10000), whole[u, t] + price)
        for (u, r), amount in whole.items():
            if r < 2:
                continue
            limit = 701 if p == 27 else 680 if u <= 194 else 702 if u <= 208 else 734
            check(amount + 72 <= limit, p, u, amount)
    print("PASS several pieces by forward partition")


if __name__ == "__main__":
    closed()
    several()
    audit_tiers61.pack(62, 42, 26)
    intervals()
