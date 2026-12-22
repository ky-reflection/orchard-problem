"""Use nine common points and the triples through them. See common61.md."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path

import centres62 as c
import cross61
import exclusive68 as ex
import narrow62
import outer64
import packs62
import pivots62
import population67
import rays65
import six62
import tiers61
import turn61
from audit_120 import check


TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = ((51, F(17, 2)),)
SMALL = {
    21: (0, 0),
    22: (7, 21),
    23: (28, 56),
    24: (63, 87),
    25: (94, 122),
    26: (129, 153),
    27: (244, 276),
}


def local():
    den, tab = rays65.side.read(TABLE, COLUMNS)
    check(not any(tab["+support"]))
    for name, row, cost, slope in turn61.rows():
        paid = sum(v * tab[k][0] for k, v in row.items() if v)
        check(16 * paid >= den[0] * (cost + 3 * slope), name)
    return population67.demand(61, *(F(tab[k][0], den[0]) for k in ("X", "E")))


def price(v, j):
    return 24 * v - 51 * (j - 9) - 168


def small():
    for m in range(12, 28):
        light, heavy = SMALL.get(m, (0, 0))
        for kind, t, pts in c.boxes.domains(m, pairs=False):
            cap = light
            marks = 6
            if kind == "circle":
                if t[0] != m or t[1] > int(m % 3 == 0):
                    continue
                cap = heavy
                marks = min(
                    6,
                    sum(
                        (z + 2 * e - t[1]) % m == 0
                        and (3 * z - t[1] + 3) % m <= 6
                        and (z - e) % m not in (0, 1, m - 1)
                        for z in range(m)
                        for e in range(m)
                    ),
                )
            for box, j in outer64.corners(pts, 21):
                narrow62.test_box(
                    list(box),
                    j,
                    cap,
                    marks,
                    (kind, t),
                    low=21,
                    m=m,
                    price=price,
                    unit=17,
                )
        if m > 21:
            check(SMALL[m - 1][1] <= light)
        if m >= 24:
            limit = max(
                {24: 41, 25: 45, 26: 53, 27: 55}[m],
                ex.audit.labels.capacities(m, m - 1)[-1],
            )
            for vs in cross61.sums(ex.audit.labels.capacities(m, m)[-1], 21):
                cost = sum(price(v, tiers61.width(v)) for v in vs)
                if sum(vs) <= limit:
                    check(cost + 102 <= light, m, vs, cost)
                check(cost + 17 * {24: 3, 25: 4, 26: 3, 27: 6}[m] <= heavy)
    for n in (10, 11, 12, 13):
        V = n * (n - 5) // 2
        last = 9 + (24 * V - 66) // 51
        check(last < 4 * n)
        pts = [
            (q, q + d, -2 * q - d)
            for q in range((last - 1) // 2)
            for d in range(3, n - 2)
        ]
        for box, j in outer64.corners(pts, 21):
            check(price(min(V, len(box)), j) + 102 <= SMALL.get(2 * n, (0, 0))[0])
    print("PASS short prices at 51")


@cache
def packing(q=0, h=0, b=0, z=0, last=26):
    if packs62.load(40, 9 * q) + packs62.load(21, h - 9 * q) + comb(b, 2) - comb(
        z, 2
    ) > 9 * comb(q, 2):
        return -10000
    check(q < 29)
    return max(
        [0]
        + [
            v + packing(q + 1, h + m, b + i, z + i * (m == 22), m)
            for m in range(22, last + 1)
            for i, v in enumerate(SMALL[m])
        ]
    )


@cache
def width(v):
    levels = (100, 102, 107, 111, 115, 119, 122, 125, 128, 130, 132, 134, 135, 136)
    return max(tiers61.width(v), 34 + sum(v >= i for i in levels) if v >= 100 else 0)


def limits(m, k, t):
    if m == 40:
        if k == "rank":
            return (
                304 if min(t, 117 - t) >= 55 else 290 if min(t, 117 - t) == 54 else 288
            )
        if k == "split":
            return 304 if 15 <= t <= 18 else 288
        return 265
    if k == "rank":
        t = min(t, 87 - t)
        return 83 if t >= 41 else 71 if t == 40 else 69
    if k == "split":
        return 80 if 11 <= t <= 13 else 72 if t == 10 else 69
    return 69


def windows(m):
    floor = 350 if m == 40 else 62
    first = 100 if m == 40 else 43
    for v in range(21, 137 if m == 40 else 67):
        for j in range(tiers61.width(v), 3 * v + 1):
            if v < first or tiers61.raw(v, j) + 36 <= floor:
                check(j >= width(v))
                check(six62.price(v, j) + 36 <= (265 if m == 40 else 69))
            if m == 40 and j >= width(v):
                for s in range(7):
                    if six62.price(v, j) + 6 * s <= 304:
                        check(price(v, j) + 17 * s <= 1244)
                    if six62.price(v, j) + 6 * s <= 290:
                        check(price(v, j) + 17 * s <= 1196)
    for k, t, pts in c.boxes.domains(m, pairs=False):
        if k == "circle" or len(pts) < first:
            continue
        for mask, j in c.choices(pts, floor, 6):
            v = mask.bit_count()
            check(j >= width(v))
            key = t[0] if k == "split" else t
            cap = limits(m, k, key)
            if six62.price(v, j) + 36 <= cap:
                continue
            box = [u for i, u in enumerate(pts) if mask >> i & 1]
            b = 6
            if k == "rank":
                b = pivots62.path(m, t, box)
            if k == "split":
                b = pivots62.split(t, box)
                if m == 40 and key >= 16:
                    b = min(b, 2 if key <= 17 else 3)
            narrow62.test_box(
                box,
                j,
                cap,
                b,
                (k, t),
                low=21,
                m=m,
                price=six62.price,
                unit=6,
                actual=True,
            )
    print("PASS 52 width and mark ceilings", m)


def paths(m):
    for x in range(8, m - 3):
        y = m - x
        for t in range((2 * x + y - 3) // 2 + 1):
            pts = [
                (a, b, t - a - b)
                for a, b in combinations(range(1, x - 1), 2)
                if b - a >= 3 and 1 <= t - a - b < y - 1
            ]
            if len(pts) < (100 if m == 40 else 43):
                continue
            for mask, j in c.choices(pts, 350 if m == 40 else 62, 6):
                cap = 265 if m == 40 else 69
                if six62.price(mask.bit_count(), j) + 36 <= cap:
                    continue
                span = 2 * ((y - 5) // 2)
                check(3 * (span + 2) < 2 * (x - 1))
                b = 2 + int(3 * span > x - 1) + int(3 * (span - 2) > x - 1)
                box = [u for i, u in enumerate(pts) if mask >> i & 1]
                narrow62.test_box(box, j, cap, b, low=21, price=six62.price, unit=6)
    peak = 96 if m == 40 else 48
    for x in range(2, m - 9):
        for y in range(2, m - 7 - x):
            for t in range(m):
                check(
                    sum(
                        0 <= t - i - j < m - 6 - x - y
                        for i in range(x)
                        for j in range(y)
                    )
                    <= peak
                )
    check(
        max(six62.price(v, width(v)) for v in range(21, peak + 1))
        <= (265 if m == 40 else 69)
    )
    print("PASS two and three paths", m)


def several():
    ex.dense.verify(61, 40, 136, 156, 500, 40, ex.middle60.chords)
    ex.dense.verify(61, 30, 85, 73, 500, 30, ex.middle60.chords)
    check(ex.audit.K(61, 40) // 6 == 199)

    @cache
    def two(v):
        return min(
            c.boxes.expansion(i) + c.boxes.expansion(v - i) for i in range(21, v - 20)
        )

    for vs in cross61.sums(156, 21):
        v = sum(vs)
        spend = (
            c.boxes.expansion(v)
            if v <= 136
            else sum(map(c.boxes.expansion, vs))
            if len(vs) == 2
            else two(v)
        )
        if spend > 199:
            continue
        bill = sum(six62.price(u, width(u)) for u in vs) + 36
        other = sum(price(u, width(u)) for u in vs) + 102
        check(bill <= 299 and other <= 1244, vs, bill, other)
        if spend <= 194:
            check(bill <= 288 and other <= 1196)
        if spend <= 177:
            check(bill <= 282)
        if spend <= 168:
            check(bill <= 265)
    for vs in cross61.sums(85, 21):
        v = sum(vs)
        b = sum(six62.price(u, width(u)) for u in vs) + 36
        if v <= 66:
            check(b <= 69)
        if v <= 73 or (len(vs) >= 3 and v <= 79):
            check(b <= 85)
            if len(vs) == 2 and v > 66 and b > 69:
                check(sum(map(c.boxes.expansion, vs)) >= 114)
        if v <= 70:
            check(b <= 76)
        if v <= 77:
            check(b - 12 <= 91)
        check(b - 18 <= 108)
    print("PASS ordered budgets")


def ranks(m, t):
    last = max(t, 3 * (m - 1) - t) + 1
    bound = 417 if m == 40 else 204
    for q in range(m + 1, last + 1):
        triples = [z for z in combinations(range(m), 3) if (sum(z) - t) % q == 0]
        u = len(triples)
        if u > (199 if m == 40 else 110):
            continue
        degree = Counter(i for row in triples for i in row)
        order = sorted(range(m), key=lambda i: -degree[i])
        prefix = [0]
        for i in order:
            prefix.append(prefix[-1] + degree[i])

        def visit(seq=(), start=0, d=3 * u):
            left = 9 - len(seq)
            if not left:
                diff = abs(sum(seq) - 3 * t)
                if diff % q and (q < last or diff < last):
                    return
                if m == 30:
                    check(d >= 195 and d - u >= 94)
                    if t >= 41:
                        check(d >= 201)
                else:
                    g = sum((sum(z) - t) % q == 0 for z in combinations(seq, 3))
                    check(d >= 408 and d - u + g >= 225)
                return
            for i in range(start, m - left + 1):
                if d - prefix[i + left] + prefix[i] > bound:
                    break
                visit(seq + (order[i],), i + 1, d - degree[order[i]])

        visit()
    print("PASS common ranks", m, t)


def split(m, x):
    n = m - x
    for shift in range(2):
        mixed = [
            (i, j, n + (shift - i - j) % n)
            for i, j in combinations(range(n), 2)
            if (shift - i - j) % n < x
        ]
        for t in range(-1, n):
            triples = mixed + [
                (i + n, j + n, k + n)
                for i, j, k in combinations(range(x), 3)
                if (i + j + k) % n == t
            ]
            u = len(triples)
            if u > (199 if m == 40 else 110):
                continue
            if m == 40 and x >= 16:
                check(t == -1)
            deg = Counter(i for row in triples for i in row)
            oval = sorted((deg[i] for i in range(n)), reverse=True)
            path = sorted((deg[i] for i in range(n, m)), reverse=True)
            for a in range(1, 10, 2):
                if t == -1 and a == 1:
                    continue
                d = 3 * u - sum(oval[: 9 - a]) - sum(path[:a])
                if m == 40:
                    check(d >= 414 and d - u >= 225)
                else:
                    check(d >= 195 and d - u >= 94)
                    if x >= 11:
                        check(d >= 201)
    print("PASS nine shared on split", m, x)


def budget():
    check(ex.audit.path.circle(61) <= 32)
    check(
        ex.oval68.pair(61, 40)[8] <= 268 * 16 and ex.oval68.pair(61, 40)[7] <= 278 * 16
    )
    check(ex.audit.path.full(61, 30)[8] <= 38 * 16)
    for m in (30, 40):
        n = m // 2
        check(3 * comb(n, 2) - 6 * (n - 1) - 3 * (n // 2) >= (426 if m == 40 else 207))
    for k, t, b, u, d in ex.models(40, 240):
        check(d > 361)
        if k == "rank" and min(t, 117 - t) == 54:
            check(d > 399)
        if k == "rank" and min(t, 117 - t) >= 55 or k == "split" and 15 <= t[1] <= 18:
            check(d > 399)
    check(all(d > 333 for b, u, d in ex.exceptions(61, 39) if b > 246))
    for v in range(21, 137):
        for j in range(tiers61.width(v), 3 * v + 1):
            if 6 * v - 12 * j + 66 <= 246:
                check(six62.price(v, j) + 36 <= 265)
    for a in range(27, 31):
        for k in range(a - 21, 10):
            x, y, z = 40 - k, a - k, 21 - a + k
            E = (39 * x + (a - 1) * y + 57 - (x - z) * y) // 2
            check(E - 216 <= 399)
            if a >= 29:
                check(E - 252 <= 361)
            if a == 30:
                check(E == 612 and E - 279 <= 333)
    check(
        (399 + 171) // 3 == 190 and (361 + 171) // 3 == 177 and (333 + 171) // 3 == 168
    )
    check(3 * 195 - 171 == 414)
    check(3 * 111 - 126 == 207)
    check((2 * 612 - 9 * 52 // 2 - 36) // 3 == 318)
    print("PASS common point allowances")


def verify():
    demand = local()
    low, _ = six62.local(61)
    small()
    check(packing() == 241)
    check(311 + F(241, 4) < demand and 311 + 61 < demand and 299 + 69 < demand)
    for m in (30, 40):
        windows(m)
        paths(m)
    several()
    budget()
    for m, first in ((40, 55), (30, 40)):
        for t in range(first, first + 4):
            ranks(m, t)
        for x in range(15, 19) if m == 40 else range(10, 14):
            split(m, x)
    check(225 + 94 > 318 and 414 + 201 > 612 and 426 + 195 > 612)
    check(max(304 + 69, 290 + 83, 299 + 72, 288 + 85, 282 + 91, 265 + 108) <= 373 < low)
    print("PASS common points", demand - 372, low - 373)


if __name__ == "__main__":
    verify()
