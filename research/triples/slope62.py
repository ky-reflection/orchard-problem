"""A boundary price of 205/4 at 62. See slope62.md."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path

import centres62 as c
import exclusive68 as ex
import fortyfour62 as prev
import narrow62
import outer64
import population67
import rays65
import tiers61
import turn61
from audit_120 import check
from pair_profile import sites

TABLE = Path(__file__).with_suffix(".csv")
# Units of 1/16, light and full circle.
SMALL = {
    21: (0, 132),
    22: (75, 158),
    23: (158, 324),
    24: (368, 496),
    25: (480, 592),
    26: (656, 682),
}


def demand():
    den, table = rays65.side.read(TABLE, ((F(205, 4), 12),))
    check(not any(table["+support"]))
    for name, row, base, slope in turn61.rows():
        paid = sum(a * table[k][0] for k, a in row.items() if a)
        check(64 * paid >= den[0] * (4 * base + 13 * slope), name)
    return population67.demand(62, *(F(table[k][0], den[0]) for k in ("X", "E")))


def price(v, j):
    return 96 * v - 205 * (j - 9) - 672


def grid(v):
    return price(v, tiers61.width(v))


@cache
def best(n, k):
    if not k:
        return 0
    return max(grid(i) + best(n - i, k - 1) for i in range(21, n - 21 * (k - 1) + 1))


def small():
    for j in range(10, 18):
        for a in range(2, j // 3 + 1):
            for b in range(a, (j - a) // 2 + 1):
                for t in range((j - 3) // 2 + 1):
                    box = [
                        (i, h, t - i - h)
                        for i in range(a)
                        for h in range(b)
                        if 0 <= t - i - h < j - a - b
                    ]
                    narrow62.test_box(box, j, 0, low=8, high=21, price=price, unit=96)
    check(price(20, 18) + 576 <= 0)
    for N in range(10, 14):
        v = N * (N - 5) // 2
        last = 9 + (96 * v - 96) // 205
        check(last < 4 * N and price(v, last + 1) + 576 <= 0)
        domain = [
            (i, i + d, -2 * i - d)
            for i in range((last - 1) // 2)
            for d in range(3, N - 2)
        ]
        for b, j in outer64.corners(domain, 21):
            check(
                price(min(len(b), v), j) + 576 <= SMALL.get(2 * N, (0,))[0],
                N,
                len(b),
                j,
            )


def aab(x, y, t, limit):
    bound = prev.marks(x, 2 * ((y - 5) // 2))
    low = next((v for v in range(21, 201) if grid(v) + 96 * bound > limit), 201)
    for box, j in outer64.corners(sites(x, y, 1, t), low):
        for v in range(len(box), low - 1, -1):
            if price(v, j) + 96 * bound <= limit:
                break
            for drop in combinations(box, len(box) - v):
                k, marks = prev.induced(x, box.difference(drop))
                if k >= j:
                    check(
                        price(v, k) + max(96 * marks, 96 * bound - 205) <= limit,
                        x,
                        y,
                        t,
                        v,
                        k,
                        marks,
                    )


def abc(m, limit):
    for x in range(2, (m - 6) // 3 + 1):
        for y in range(x, (m - 6 - x) // 2 + 1):
            z = m - 6 - x - y
            for t in range(m):
                v = sum(0 <= t - i - j < z for i in range(x) for j in range(y))
                check(all(grid(i) <= limit for i in range(21, v + 1)))


def single(m):
    light, full = SMALL.get(m, (0, 0))
    for kind, key, pts in c.boxes.domains(m, pairs=False):
        if len(pts) < 21:
            continue
        marks = 6
        target = light
        if kind == "circle":
            h, r = key
            if h != m or r > int(h % 3 == 0):
                continue
            marks = min(
                6,
                sum(
                    (z + 2 * e - r) % h == 0
                    and (3 * z - r + 3) % h <= 6
                    and (z - e) % h not in (0, 1, h - 1)
                    for z in range(h)
                    for e in range(h)
                ),
            )
            target = full
        for b, j in outer64.corners(pts, 21):
            narrow62.test_box(
                list(b),
                j,
                target,
                marks,
                (kind, key),
                low=21,
                m=m,
                price=price,
                unit=96,
                actual=True,
            )
    for x in range(8, m - 3):
        for t in range((m + x - 3) // 2 + 1):
            aab(x, m - x, t, light)
    abc(m, light)


def several(m):
    cutoff = {24: 41, 25: 45, 26: 53}.get(m, 41)
    ex.dense.verify(62, m, 200, cutoff, 500, m, ex.middle60.chords)
    budget = ex.audit.path.pure(m) // 6
    check(3 * c.boxes.expansion(21) > budget)
    peak = ex.audit.labels.capacities(m, m)[-1]
    if m <= 23:
        check(peak < 42)
        return
    light, full = SMALL[m]
    proper = ex.audit.labels.capacities(m, m - 1)[-1]
    if max(proper, cutoff) >= 42:
        check(best(max(proper, cutoff), 2) + 576 <= light, m, proper, cutoff)
    check(best(peak, 2) + 96 * {24: 3, 25: 4, 26: 3}[m] <= full)


@cache
def packed(m, r=0, h=0, b=0, c22=0, last=26):
    load = tiers61.packs62.load(m, 9 * r) + tiers61.packs62.load(62 - m, h - 9 * r)
    if load + comb(b, 2) - comb(c22, 2) > 9 * comb(r, 2):
        return -100000
    check(r < 30)
    return max(
        [0]
        + [
            v + packed(m, r + 1, h + a, b + i, c22 + i * (a == 22), a)
            for a in range(21, last + 1)
            for i, v in enumerate(SMALL[a])
            if v
        ]
    )


class Prices:
    def path_prices(self, length, omit):
        check(length == 42 and not omit)
        ex.dense.path_prices(45, 500, 42)

    def paths(self, x, y, a, i, b, j, v, w):
        def cost(n):
            return max([grid(r) for r in range(21, n + 1)] + [-100000])

        if cost(v) + cost(w) + 576 <= 6444:
            return
        check((x, y, a, b) in ((24, 21, 1, 3), (25, 20, 1, 3)), x, y, a, b, v, w)
        check(cost(124) + cost(w) + 576 <= 6444)
        check(cost(w) <= 0)
        for box, J in outer64.corners(sites(x, y, 1, i), 125):
            check(price(len(box), J) + cost(w) + 576 <= 6444)


def primary():
    check(not any(ex.audit.path.full(62, 45)))
    for N in range(21, 26):
        check(not prev.tracks68.closed(45, 42, N, 62))
    for x in range(8, 42):
        for t in range((x + 42) // 2 + 1):
            aab(x, 45 - x, t, 6444)
    abc(45, 6444)
    for v in range(21, 154):
        for j in range(tiers61.width(v), 3 * v + 1):
            check(min(price(v, j) + 576, 16 * 367 + 3 * (j - 9)) <= 6444)
    ex.dense.verify(
        62,
        45,
        153,
        160,
        500,
        42,
        ex.middle60.chords,
        profile=Prices(),
        max_split=42,
        grid=True,
    )
    expand = c.boxes.expansion
    check(ex.audit.K(62, 45) // 6 == 257)
    for a in range(21, 135):
        for b in range(21, 156 - a):
            check(expand(a) + expand(b) + expand(176 - a - b) > 257)
    check(best(160, 2) + 576 <= 6444)
    check(max(best(175, k) for k in range(3, 9)) + 576 <= 6444)
    print("PASS primary at 45")


def verify():
    small()
    for m in range(12, 27):
        single(m)
        if m >= 21:
            several(m)
    check(packed(45) == 686)
    primary()
    gap = demand() - F(6444 + 686, 16)
    check(gap > 0)
    print("PASS largest 45 at 62", gap)


if __name__ == "__main__":
    verify()
