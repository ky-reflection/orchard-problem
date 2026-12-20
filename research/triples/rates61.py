"""Two boundary rates with the transferred offer. See turn61.md."""

from fractions import Fraction as F
from functools import cache
from math import isqrt

import centres62 as c
import cross61
import exclusive68 as ex
import hinge61
import narrow62
import packs62
import turn61
from audit_120 import check

ROWS = {61: (36, 37), 62: (40,)}


def price(p, v, j):
    # Half units.
    return 12 * v - (p // 2) * (j - 9) - 84


def single(m):
    for kind, key, cells in c.boxes.domains(m, pairs=False):
        if kind == "circle" or len(cells) < 85:
            continue
        check(len(cells) <= {37: 113, 40: 136}[m])
        for mask, j in c.choices(cells, 300, 6):
            sub = [p for i, p in enumerate(cells) if mask >> i & 1]
            for p, unit in ((54, 6), (50, 7)):
                if p == 54:
                    cap = 402 if m == 37 else 594
                    if m == 40 and (kind != "split" or key[:2] != (17, 23)):
                        cap = 564
                else:
                    cap = 480 if m == 37 else 644
                    if m == 37 and kind == "split" and key[:2] == (13, 24):
                        cap = 463
                narrow62.test_box(sub, j, cap, model=(kind, key), m=m,
                                  price=lambda v, h: price(p, v, h), unit=unit)
    for v in range(21, 137):
        for j in range(isqrt(12 * v - 4) + 1, 3 * v + 1):
            if v < 85 or price(54, v, j) + 36 <= 300:
                check(price(54, v, j) + 36 <= 402 and price(50, v, j) + 42 <= 463)
    check(ex.side_boxes.bound(32)[0] <= 16 * 150)
    if m == 40:
        for p, unit, limit in ((54, 6, 564), (50, 7, 644)):
            index = c.audit72.labels.PRICES.index(p)
            check(ex.oval68.pair(62, 40)[index] + 48 * unit <= 8 * limit)
    print("PASS single pieces", m)


def multiple(n, m, p, upper, cap):
    low = 21 if p == 50 else 30
    _, cutoff = ex.LIMITS[n, m]
    peak = {36: 105, 37: 113, 40: 136}[m]
    check(all(c.boxes.expansion(v) >= v + 19 for v in range(low, upper + 1)))
    check(max(peak, upper - 57) <= cutoff)
    for sizes in cross61.sums(cutoff, low):
        if len(sizes) == 2 and sum(sizes) > peak and sum(map(c.boxes.expansion, sizes)) > upper:
            continue
        if len(sizes) >= 3 and sum(sizes) > upper - 57:
            continue
        total = sum(price(p, v, isqrt(12 * v - 4) + 1) for v in sizes)
        check(total + (42 if p == 50 else 36) <= cap, m, sizes)


@cache
def fee(u):
    # Upper envelope over unmarked P=48 amounts up to u.
    if not u:
        return 42
    j = next(j for j in range(9, 100) if 6 * ((j*j+3)//12) - 12*j + 66 >= u)
    return max(fee(u-6), 2*u + 42 - (j-9))


def large(n, m, a, demand):
    result = 0
    for k in range(m + a - n, 10):
        x, y, z = m - k, a - k, n - m - a + k
        limit = c.audit72.K(n, m) + k * (3*a - 2*k - 1)
        exclusive = (x*(m-1) + y*(a-1) + n-4 - x*y + z*y) // 2
        for u, d, p in ex.offers(n, m):
            for w, e, q in ex.offers(n, a):
                if 6*(u+w) > limit or d + e > exclusive:
                    continue
                first = fee(p)
                if m == 37:
                    first = min(first, 480)
                    if exclusive - e <= 334:
                        first = min(first, 463)
                if m == 40 and exclusive - e <= 408:
                    first = min(first, 644)
                result = max(result, first + fee(q))
    check(0 < result < 2*demand, n, m, a, result, demand)
    print("PASS price 50", n, m, a, F(result, 2), "gap", demand - F(result, 2))


def verify():
    need = turn61.prices()
    earlier = hinge61.local()
    # Subadditivity of width losses for positive unmarked pieces.
    def width(t):
        return next(j-9 for j in range(9, 100) if 6*((j*j+3)//12) - 12*j + 66 >= t)
    for u in range(6, 325, 6):
        for w in range(6, u, 6):
            check(width(u) <= width(w) + width(u-w))
    for n, sizes in ROWS.items():
        for m in sizes:
            U = c.audit72.K(n, m) // 6
            if m != 36:
                single(m)
            check(max(p for u, d, p in ex.offers(n, m)) <= 324)
            multiple(n, m, 54, U, {36: 357, 37: 402, 40: 564}[m])
    check(c.audit72.K(61, 36) <= c.audit72.K(62, 36))
    check(ex.oval68.pair(61, 36)[10] + 288 <= 8 * 357)
    multiple(61, 37, 50, 175, 480)
    multiple(61, 37, 50, 165, 463)
    multiple(62, 40, 50, 193, 644)
    check((334 + 9 * 18) // 3 == 165 and (408 + 9 * 19) // 3 == 193)
    check(all((kind == "split" and key == (24, 13)) or d > 334
              for kind, key, amount, u, d in ex.models(37, 222)))
    check(max(p for u, d, p in ex.offers(61, 36)) <= 210)
    for m, top, cap in ((36, 30, 357), (37, 29, 402)):
        cost = F(cap, 2) + cross61.secondary(m, top)
        check(cost < need[61, 54])
        print("PASS price 54 at 61", m, cost, "gap", need[61, 54]-cost)
        for a in range(top+1, 71-m):
            if (m, a) in ((36, 31), (36, 32), (37, 30)):
                r = 3 if m + a == 67 else 8
                target = need[61, 48] if r == 3 else earlier[61, r]
                check(ex.bound(61, m, a) + 6*r < target)
            else:
                large(61, m, a, need[61, 50])
    # Two budgets when the secondary is an entire 27-circle.
    check(packs62.singles(40, 26) <= 30 and packs62.singles(40, 27) <= 45)
    check(297 + 30 < need[62, 54])
    check((c.audit72.K(62, 40) + 9*(3*27 - 19)) // 6 - 108 == 185)
    check(min(u for kind, key, amount, u, d in ex.models(40, 306)
              if kind == "split" and key == (23, 17)) > 185)
    check(282 + 45 < need[62, 54])
    for a in range(28, 32):
        large(62, 40, a, need[62, 50])


if __name__ == "__main__":
    verify()
