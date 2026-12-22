"""Complete the 41-point split models and tabulate secondary ceilings."""

from functools import cache
from itertools import combinations
from math import comb

import common61 as c
import intersections61 as large
import oval41
import slope62
from audit_120 import check


@cache
def packed(r=0, h=0, b=0, z=0, last=26):
    load = c.packs62.load(41, 9 * r) + c.packs62.load(20, h - 9 * r)
    if load + comb(b, 2) - comb(z, 2) > 9 * comb(r, 2):
        return -10000
    check(r <= 9)
    return max(
        [0]
        + [
            v + packed(r + 1, h + m, b + i, z + i * (m == 22), m)
            for m in range(22, last + 1)
            for i, v in enumerate(c.SMALL[m])
        ]
    )


def sum_bound(total, rate):
    return max(
        [0]
        + [
            sum(rate(v, c.tiers61.width(v)) for v in vs)
            for vs in c.cross61.sums(total, 21)
        ]
    )


def threshold(m, left):
    return 591 - left - (m * (61 - m) - 56) // 2


def secondary():
    check(packed() == 182)
    for m, cut in ((27, 55), (28, 64), (29, 66)):
        c.ex.dense.verify(61, m, 90, cut, 500, m, c.ex.middle60.chords)
        for kind, key, B, rows in large.models(m):
            check(large.bound(kind, key, m, B, 656), m, kind, key)
            if len(rows) <= threshold(m, 65):
                check(large.bound(kind, key, m, B, 540), m, kind, key)
        slope62.abc(m, 1080)
        for k, t, pts in c.c.boxes.domains(m, pairs=False):
            if k != "circle" or t[0] != m or t[1] > int(m % 3 == 0):
                continue
            marks = min(
                6,
                sum(
                    (u + 2 * e - t[1]) % m == 0
                    and (3 * u - t[1] + 3) % m <= 6
                    and (u - e) % m not in (0, 1, m - 1)
                    for u in range(m)
                    for e in range(m)
                ),
            )
            w = sum((sum(r) - t[1]) % m == 0 for r in combinations(range(m), 3))
            check(w > threshold(m, 65))
            for B, j in c.outer64.corners(pts, 21):
                check(large.price(len(B), j) + marks * 48 <= (656 if m <= 28 else 792))
        peak = c.ex.audit.labels.capacities(m, m)[-1]
        check(peak <= 77 and c.ex.audit.path.pure(m) // 6 - 57 <= 69)
        if m == 29:
            check(
                all(
                    len(pts) <= 64
                    for kind, t, pts in c.c.boxes.domains(m, pairs=False)
                    if kind != "circle"
                )
            )
    n = 14
    V = n * (n - 5) // 2
    last = 9 + (48 * V - 48) // 103
    check(last < 4 * n and large.price(V, last + 1) + 288 <= 0)
    strip = [
        (q, q + d, -2 * q - d) for q in range((last - 1) // 2) for d in range(3, n - 2)
    ]
    for B, j in c.outer64.corners(strip, 21):
        check(large.price(min(V, len(B)), j) + 288 <= 540)
    check(3 * c.c.boxes.expansion(21) > threshold(27, 65))
    check(c.c.boxes.expansion(65) > threshold(27, 65))
    check(sum_bound(64, large.price) + 288 <= 540)
    check(sum_bound(70, large.price) + 288 <= 656)
    check(sum_bound(77, large.price) + 288 <= 792)
    check(max(max(v) for v in slope62.SMALL.values()) <= 1080)
    print("PASS secondary caps at 41")


def verify():
    secondary()
    check(oval41.LIMITS[27] == 65 and oval41.LIMITS[28] == 52)
    check(min((12 - h) * (14 - 9 + h) for h in range(10)) >= 42)
    check(threshold(29, 42) < 125)
    rates = {51: c.local(), 103: large.local()}
    gaps = []
    for k, t, pts in c.c.boxes.domains(41, pairs=False):
        if k != "split" or t[1] < 27:
            continue
        b, N, e = t
        marks = 2 if N <= 28 else 6
        cap = 2512 if N == 27 else 2368 if N <= 29 else 2094
        other = 540 if N == 27 else 656 if N <= 29 else 792
        check(sum_bound(len(pts), large.price) + 288 <= cap)
        check(sum_bound(len(pts), c.price) + 102 <= 1304)
        for B, j in c.outer64.corners(pts, 100):
            check(large.price(len(B), j) + 48 * marks <= cap)
            check(c.price(len(B), j) + 17 * marks <= 1304)
        for v in range(21, 100):
            check(large.price(v, c.tiers61.width(v)) + 48 * marks <= cap)
            check(c.price(v, c.tiers61.width(v)) + 17 * marks <= 1304)
        gaps.extend([rates[51] - c.F(1304 + 182, 4), rates[103] - c.F(cap + other, 8)])
    check(min(gaps) > 0)
    print("PASS remaining full splits at 41", min(gaps))


if __name__ == "__main__":
    verify()
