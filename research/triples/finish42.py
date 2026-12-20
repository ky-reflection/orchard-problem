"""The remaining classes at 42 of 61. See finish42.md."""

from functools import cache
from itertools import combinations
from math import comb

import common61 as c
import deletion64
import finish41
import intersections61 as large
import slope62
import tails61
from audit_120 import check


@cache
def packing(r=0, h=0, b=0, z=0, last=26):
    load = c.packs62.load(42, 9 * r) + c.packs62.load(19, h - 9 * r)
    if load + comb(b, 2) - comb(z, 2) > 9 * comb(r, 2):
        return -10000
    check(r < 10)
    return max([0] + [
        v + packing(r + 1, h + m, b + i, z + i * (m == 22), m)
        for m in range(22, last + 1) for i, v in enumerate(c.SMALL[m])
    ])


def secondary():
    check(packing() == 153)
    check(61 + 27 - 42 - 27 <= 20)
    for m in (27, 28):
        slope62.abc(m, 992)
        for k, t, P, rows in large.models(m):
            check(len(P) <= 55)
            check(large.bound(k, t, m, P, 560))
            if not large.bound(k, t, m, P, 496):
                check(deletion64.surviving(m, rows) >= 4)
        for k, t, P in c.c.boxes.domains(m, pairs=False):
            if k != "circle":
                check(len(P) <= 55)
                continue
            if t[0] != m or t[1] > int(m == 27):
                continue
            count = sum((sum(r) - t[1]) % m == 0 for r in combinations(range(m), 3))
            marks = min(6, sum(
                (z + 2 * e - t[1]) % m == 0 and (3 * z - t[1] + 3) % m <= 6
                and (z - e) % m not in (0, 1, m - 1)
                for z in range(m) for e in range(m)
            ))
            cap = 594 if t == (27, 0) else 560
            if cap > 560:
                check(count == 109)
            for box, j in c.outer64.corners(P, 21):
                check(large.price(len(box), j) + marks * 48 <= cap)
            check(tails61.sum_bound(len(P), large.price) + marks * 48 <= cap)
        check(c.ex.audit.path.pure(m) // 6 - 57 <= 60)
    check(tails61.sum_bound(66, large.price) + 288 <= 560)
    check(tails61.sum_bound(63, large.price) + 288 <= 496)
    check(deletion64.surviving(41, deletion64.ranks(41, 55)) >= 61)
    check(tails61.threshold(27, 61) <= 99 and 99 - 38 <= 63)
    check(2 * (109 + 49) > 441 - 9 * (23 - 9))
    check(tails61.threshold(27, 52) < 109)
    print("PASS secondary prices at 42")


def models():
    for m, k, t, pts in finish41.models():
        if k != "repeat":
            yield m, k, t, pts
    for m in (41, 42):
        for k, t, pts in c.c.boxes.domains(m, pairs=False):
            if m == 41:
                if k == "rank" and t == 55:
                    yield m, k, t, pts
            elif k == "repeat" or k == "rank" and t <= 53:
                yield m, k, t, pts
    for x in range(8, 39):
        for t in range((42 + x - 3) // 2 + 1):
            yield 42, "two", (x, t), large.sites(x, 42 - x, 1, t)


def width(v):
    grid = c.tiers61.width(v)
    return max(grid, 34 + sum(v >= i for i in (100, 103, 109, 114, 118, 122))) if v >= 100 else grid


def intact(m, k, t):
    if k == "rank":
        rows = deletion64.ranks(m, t)
    else:
        check(k == "two")
        x, total = t
        rows = [(i, j, x + total - i - j) for i, j in combinations(range(x), 2)
                if 0 <= total - i - j < m - x]
    check(deletion64.surviving(m, rows) >= 49)
    check(deletion64.surviving(m, rows, 8) >= 52)


def intervals():
    for x in range(2, 13):
        for y in range(x, (36 - x) // 2 + 1):
            for t in range(37):
                v = sum(0 <= t - i - j < 36 - x - y for i in range(x) for j in range(y))
                check(v <= 108 and (v < 100 or width(v) <= c.tiers61.width(v)))
    check(c.ex.dense.separate(21) < 100)
    for m, k, t, pts in models():
        if len(pts) < 100:
            continue
        check(len(pts) <= 141)
        special = False
        for box, j in c.outer64.corners(pts, 100):
            v = len(box)
            check(j >= width(min(v, 121)))
            if v >= 113 and j <= 37:
                special = True
        if len(pts) <= 106:
            continue
        marks = 2 if k == "split" and m == 40 and t[0] in (16, 17) else 6
        if len(pts) > 136:
            check(k == "rank")
        if k == "rank" and m == 41 and t == 55:
            check(large.bound(k, t, m, pts, 2552))
        elif not large.bound(k, t, m, pts, 2460, marks):
            check(large.bound(k, t, m, pts, 2478, marks), m, k, t)
            special = True
        if special or len(pts) > 136:
            intact(m, k, t)
    print("PASS projection prices and shared positions at 42")


class Exceptions:
    def path_prices(self, length, omit):
        check(length == 42 and tuple(omit) == tuple(range(54, 70)))
        c.ex.dense.path_prices(42, 550, 42, omit)

    def split(self, N, x, a, b):
        check(b < 21)

    def paths(self, x, y, a, i, b, j, v, w):
        check(min(v, w) < 21)


def several():
    check(c.ex.audit.K(61, 42) // 6 == 220)
    c.ex.dense.verify(
        61, 42, 141, 138, 550, 42, c.ex.middle60.chords,
        profile=Exceptions(), max_split=40, omit_sums=tuple(range(54, 70)),
        nominal_cap=220, min_aaa=21, rank_omissions=tuple((41, t) for t in range(56, 65)),
    )
    E = c.c.boxes.expansion
    for n in range(158, 164):
        check(min(E(v) + E(n - v) for v in range(21, n - 20)) > 220)
        for parts in c.cross61.sums(n, 21):
            if sum(parts) == n:
                check(sum(map(E, parts)) > 220)
    check(220 - 3 * 19 == 163)
    for vs in c.cross61.sums(157, 21):
        n = sum(vs)
        if len(vs) == 2 and n > 141:
            continue
        bill = sum(large.price(v, width(v)) for v in vs) + 288
        check(sum(c.price(v, width(v)) for v in vs) + 102 <= 1335)
        if len(vs) >= 3 or n <= 136:
            check(bill <= 2460)
            continue
        # In one class this is a path with at most four marks.
        check(bill - 96 <= 2478)
        if n <= 138 and bill > 2460:
            check(vs == (24, 113) and bill <= 2484 and bill - 103 <= 2460)
    print("PASS class and partition bounds at 42")


def verify():
    secondary()
    intervals()
    several()
    for v in range(21, 142):
        for j in range(c.tiers61.width(v), 3 * v + 1):
            for h in range(7):
                if large.price(v, j) + 48 * h <= 2552:
                    check(c.price(v, j) + 17 * h <= 1335)
    small = c.local() - c.F(1335 + 153, 4)
    big = large.local() - c.F(max(2460 + 594, 2484 + 560, 2552 + 496), 8)
    check(min(small, big) > 0)
    print("PASS 42 of 61", small, big)


if __name__ == "__main__":
    verify()
