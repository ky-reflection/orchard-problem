"""Two fractional slopes at 38. Amounts in twentieths except in packing."""

from fractions import Fraction as F
from functools import cache
from math import comb, isqrt
from pathlib import Path

import centres62
import cross61
import exclusive68 as ex
import narrow62
import packs62
import population67
import rays65
import rates61
import turn61
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = ((F(253, 5), 8), (F(272, 5), 8))


def local():
    den, table = rays65.side.read(TABLE, COLUMNS)
    check(not any(table["+support"]))
    for name, row, c, s in turn61.rows():
        terms = [(v, table[k]) for k, v in row.items() if v]
        for i, slope in enumerate((13, 32)):
            check(
                80 * sum(v * t[i] for v, t in terms) >= den[i] * (5 * c + slope * s),
                name,
            )
    return [
        population67.demand(61, *(F(table[k][i], den[i]) for k in ("X", "E")))
        for i in range(2)
    ]


def value(v, j, slope=253):
    return 120 * v - slope * (j - 9) - 840


def grid(v):
    return max(17, isqrt(12 * v - 4) + 1)


def single():
    for m, floor in ((38, 4300), (32, 1800)):
        for kind, key, points in centres62.boxes.domains(m, pairs=False):
            if kind == "circle" or len(points) < 30:
                continue
            check(len(points) <= (120 if m == 38 else 78))
            for mask, j in centres62.choices(points, floor // 10 - 100, 6):
                box = [x for i, x in enumerate(points) if (mask >> i) & 1]
                if m == 38:
                    narrow62.test_box(box, j, 1144, model=(kind, key), m=m)
                    target = 5184
                else:
                    target = 2450
                    if (
                        kind == "rank"
                        and key in (42, 43, 50, 51)
                        or kind == "split"
                        and key[0] in (10, 11)
                    ):
                        target = 2330
                narrow62.test_box(
                    box, j, target, model=(kind, key), m=m, price=value, unit=80
                )
        for v in range(21, 121):
            for j in range(grid(v), 3 * v + 1):
                if v < 30 or rates61.price(54, v, j) + 36 <= floor // 10 - 100:
                    check(value(v, j) + 480 <= floor)
    check(ex.oval68.pair(61, 38)[6] <= 228 * 16)
    check(ex.oval68.pair(61, 38)[10] <= 192 * 16)
    check(ex.audit.path.full(61, 32)[6] <= 93 * 16)
    check(ex.audit.path.full(61, 32)[7] <= 92 * 16)
    check(
        all(
            (kind == "rank" and key in (43, 50))
            or (kind == "split" and key == (21, 11))
            for kind, key, _, _, e in ex.models(32, 102)
            if e <= 231
        )
    )
    check(not list(ex.models(31, 102)))
    check(ex.cap(32, 31, 87, 126, 155) <= 132)
    print("PASS single intervals at 38 and 32")


def multiple():
    # Two positive pieces or more, outside complete pairs.
    for m, U, peak, cap in (
        (38, 182, 120, 5184),
        (32, 144, 85, 2450),
        (32, 122, 78, 2330),
    ):
        S = ex.LIMITS[61, m][1]
        check(all(centres62.boxes.expansion(v) >= v + 19 for v in range(21, U + 1)))
        for vs in cross61.sums(max(S, peak, U - 57), 21):
            if len(vs) == 2 and sum(vs) > peak:
                if sum(vs) > S or sum(map(centres62.boxes.expansion, vs)) > U:
                    continue
            # Three classes use at least 57 extra nominal triples.
            check(sum(value(v, grid(v)) for v in vs) + 480 <= cap, m, U, vs)
            if m == 38 and min(vs) >= 30:
                check(sum(value(v, grid(v), 272) for v in vs) + 480 <= 4576)
    print("PASS multiple prices")


def circle():
    # A single class above 87 sites must be on a circle.
    pts = next(
        pts
        for k, t, pts in centres62.boxes.domains(32, pairs=False)
        if k == "circle" and t == (32, 0)
    )
    widths = [0] + [grid(v) for v in range(1, 101)]
    for v in range(60, 101):
        widths[v] = 50
    for mask, j in centres62.choices(pts, -600, 6):
        for v in range(60, mask.bit_count() + 1):
            widths[v] = min(widths[v], j)
    check(all(rates61.price(54, v, 49) + 36 > -600 for v in range(60, 101)))
    check(max(value(v, widths[v]) for v in range(21, 101)) + 240 <= 2902)
    for vs in cross61.sums(100, 21):
        if len(vs) == 2 and sum(vs) > 87:
            check(sum(value(v, widths[v]) for v in vs) + 240 <= 2902, vs)
        else:
            check(sum(value(v, grid(v)) for v in vs) + 480 <= 2902, vs)


@cache
def packing(q=0, total=0, last=28, b=0):
    if packs62.load(38, 9 * q) + packs62.load(23, total - 9 * q) + comb(
        b, 2
    ) > 9 * comb(q, 2):
        return -10000
    check(q < 20)
    return max(
        [0]
        + [
            v + packing(q + 1, total + a, a, b + i)
            for a in range(23, last + 1)
            for i, v in enumerate(narrow62.FEES[a])
            if v
        ]
    )


def fee(u):
    return 20 * u + 480 - 13 * (2 * u + 42 - rates61.fee(u))


def compare(a):
    high = 0
    for k in range(a - 23, 10):
        x, y, z = 38 - k, a - k, 23 - a + k
        E = (37 * x + (a - 1) * y + 57 - (x - z) * y) // 2
        for u, d, p in ex.offers(61, 38):
            for w, e, q in ex.offers(61, a):
                if d + e > E or 6 * (u + w) > 1095 + k * (3 * a - 2 * k - 1):
                    continue
                first = min(fee(p), 5184)
                second = fee(q)
                if a == 32:
                    if E - d <= 231:
                        second = min(second, 2330)
                    elif E - d < 300:
                        second = min(second, 2450)
                    if q > 132:
                        check(w >= 155)
                        second = min(second, 2902)
                high = max(high, first + second)
    return F(high, 20)


def verify():
    low, high = local()
    print("demands", low, high)
    single()
    multiple()
    circle()
    check(packing() == 246)
    check(F(1144 + 246, 5) < high)
    check(ex.bound(61, 38, 29) + 18 == 354 < turn61.prices()[61, 48])
    check(fee(102) <= 2330 and fee(108) <= 2450 and fee(132) <= 2902)
    check(all(fee(u) < fee(u + 6) for u in range(0, 264, 6)))
    for a in range(30, 33):
        bill = compare(a)
        check(0 < bill < low, a, bill, low)
        print("PASS fractional slope", a, bill, low - bill)


if __name__ == "__main__":
    verify()
