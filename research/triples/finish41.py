"""Remaining classes at 41 of 61. All large prices in eighths. See finish41.md."""

from itertools import combinations
from math import comb

import common61 as c
import deletion64
import intersections61 as large
import tails61
from audit_120 import check
from pair_profile import sites


def secondary():
    # Reuse the tails61 single-class and two-class bounds.
    check(tails61.packed() == 182)
    check(tails61.threshold(29, 34) < 125)
    for m in range(27, 30):
        limit = tails61.threshold(m, 55)
        check(limit <= 105 < 27 * 24 // 6)
        for kind, key, pts, rows in large.models(m):
            if len(rows) <= limit:
                check(large.bound(kind, key, m, pts, 576), m, kind, key)
    check(105 - 3 * 19 <= 66 and tails61.sum_bound(66, large.price) + 288 <= 576)
    check(61 + 27 - 41 - 27 <= 20)
    print("PASS secondary at 41 with 55 intact triples")


def models():
    # Test actual path and split lengths. Smaller repeated-path models
    # embed in the largest triangle without using their mark geometry.
    for m in range(36, 42):
        for k, t, pts in c.c.boxes.domains(m, pairs=False):
            if k == "rank" and 2 * t <= 3 * (m - 1) and (m < 41 or t < 55):
                yield m, k, t, pts
            if k == "split" and m < 41 or k == "repeat" and m == 41:
                yield m, k, t, pts
        for x in range(8, m - 3):
            for t in range((m + x - 3) // 2 + 1):
                yield m, "two", (x, t), sites(x, m - x, 1, t)


def surviving(m, k, t):
    if k == "rank":
        rows = deletion64.ranks(m, t)
    elif k == "split":
        x, N, e = t
        rows = deletion64.split(N, x, e)
    else:
        check(k == "two")
        x, total = t
        rows = [
            (i, j, x + total - i - j)
            for i, j in combinations(range(x), 2)
            if 0 <= total - i - j < m - x
        ]
    return deletion64.surviving(m, rows)


def width(v):
    return c.width(v) - int(v in (102, 107, 111))


def short():
    check(c.ex.audit.path.circle(61) == 32)
    check(max(c.ex.dense.nominal(n) for n in range(12, 33)) <= 100)
    check(max(len(p) for k, _, p in c.c.boxes.domains(35, pairs=False) if k != "circle") < 100)
    check(max(c.ex.dense.top(c.ex.dense.windows(x, 35 - x)) for x in range(8, 32)) < 100)
    check(c.ex.dense.separate(21) < 100)
    for x in range(2, 12):
        for y in range(x, (35 - x) // 2 + 1):
            z = 35 - x - y
            for t in range(35):
                v = sum(0 <= t - i - j < z for i in range(x) for j in range(y))
                check(v <= 102 and (v < 100 or width(v) <= c.tiers61.width(v)))
    for v in range(21, 107):
        check(large.price(v, c.tiers61.width(v)) + 288 <= 2260)


def intervals():
    short()
    check(591 - (40 * 21 - 56) // 2 == 199)
    for x in (16, 17):
        N = 40 - x
        mixed = min(len(deletion64.split(N, x, e)) for e in range(2))
        path = min(
            sum(sum(r) % N == t for r in combinations(range(x), 3)) for t in range(N)
        )
        check(mixed + path > 199 and 3 * (x - 3) < 2 * N)

    count = 0
    for m, k, t, pts in models():
        if len(pts) < 100:
            continue
        check(len(pts) <= 139)
        for box, j in c.outer64.corners(pts, 100):
            check(j >= width(min(len(box), 118)), m, k, t, len(box), j)
        if len(pts) <= 106:
            continue
        marks = 2 if k == "split" and m == 40 and t[0] in (16, 17) else 6
        cap = 2260 if len(pts) <= 128 else 2396 if len(pts) <= 136 else 2472
        for bound in (2260, 2396, 2472):
            if bound >= cap and large.bound(k, t, m, pts, bound, marks):
                break
        else:
            check(False, m, k, t)
        if bound > 2260:
            check(surviving(m, k, t) >= (55 if bound > 2396 else 34), m, k, t)
            count += 1
    print("PASS interval prices at 41", count)


class Exceptions:
    def path_prices(self, length, omit):
        check(length == 41 and tuple(omit) == tuple(range(55, 66)))
        c.ex.dense.path_prices(41, 550, 41, omit)

    def split(self, N, x, first, second):
        check(second < 21, N, x, first, second)


def several():
    check(c.ex.audit.K(61, 41) // 6 == 209)
    c.ex.dense.verify(
        61, 41, 139, 132, 550, 41, c.ex.middle60.chords,
        profile=Exceptions(), max_split=40, omit_sums=tuple(range(55, 66)),
        nominal_cap=209, min_aaa=21,
    )
    expand = c.c.boxes.expansion
    check(all(expand(v) >= v + 19 for v in range(21, 140)))
    check(209 - 3 * 19 == 152)
    for vs in c.cross61.sums(152, 21):
        V = sum(vs)
        if len(vs) == 2 and V > 139:
            continue
        amount = sum(large.price(v, width(min(v, 118))) for v in vs) + 288
        if len(vs) > 2:
            check(amount <= 2260, vs, amount)
            continue
        if V <= 132 and amount > 2260:
            check(amount <= 2396 and sum(map(expand, vs)) >= 190, vs)
        if V <= 128:
            check(amount <= 2260)
        check(amount <= (2396 if V <= 136 else 2472))
    check(190 - 9 * 32 // 2 - comb(9, 2) // 3 == 34)
    print("PASS distinct classes and partitions at 41")


def verify():
    secondary()
    intervals()
    several()
    check(all(c.price(v, j) + 17 * h <= 1304
              for v in range(21, 140) for j in range(c.tiers61.width(v), 3 * v + 1)
              for h in range(7) if large.price(v, j) + 48 * h <= 2472))
    for vs in c.cross61.sums(152, 21):
        if len(vs) > 2 or sum(vs) <= 139:
            check(sum(c.price(v, width(min(v, 118))) for v in vs) + 102 <= 1304)
    small = c.local() - c.F(1304 + 182, 4)
    big = large.local() - c.F(max(2260 + 792, 2396 + 656, 2472 + 576), 8)
    check(min(small, big) > 0)
    print("PASS 41 of 61", small, big)


if __name__ == "__main__":
    verify()
