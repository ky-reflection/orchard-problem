"""First four residual supports at 60, including the 360 peak. See opening60.md."""

from fractions import Fraction as F
from itertools import combinations
from math import comb

import audit72
import balance65
import deletion64
import exclusive68 as ex
import four60
import middle60
import population67 as pop
import small64
import tracks68
from audit_120 import check

ROWS = {
    38: (264, 29, F(189, 2), (348, 366)),
    39: (294, 28, 75, (366, 378)),
    40: (324, 26, 60, (378, 378, 396)),
    41: (360, 26, F(91, 2), (408, 414)),
}


def small(m):
    best = 0

    def visit(rows, value):
        nonlocal best
        q = len(rows)
        b = sum(f for a, f in rows)
        c = rows.count((22, 1))
        total = sum(a for a, f in rows)
        used = small64.load(m, 9 * q) + small64.load(60 - m, total - 9 * q)
        if used + comb(b, 2) - comb(c, 2) > 9 * comb(q, 2):
            return
        best = max(best, value)
        for a, fees in small64.COST.items():
            for f, price in enumerate(fees):
                if price and (not rows or rows[-1] >= (a, f)):
                    visit(rows + ((a, f),), value + price)

    visit((), 0)
    return F(best, 2)


def pivot(m, t):
    # A central flex cannot be used. The two remaining flexes
    # allow at most four marks even without the order test.
    for z in range(2, m - 2):
        if abs(3 * z - t) <= 3:
            for e in range(3, m - 3):
                if abs(e - z) >= 3:
                    check(0 < abs(z + 2 * e - t) < m)
    if (m, t) != (41, 60):
        return
    # Two marks at one noncentral flex force two consecutive
    # pivots or two pivots with exactly one intervening rank.
    for z in range(2, m - 2):
        for e in range(3, m - 3):
            if abs(z - e) < 3:
                continue
            h = abs(z + 2 * e - t)
            if h:
                check(h < m or abs(abs(3 * z - t) - h) > 3)
    for b in range(3, m - 3):
        if (b - t) % 2 == 0:
            continue
        order = abs(3 * b - t)
        if order >= m:
            count = sum((sum(row) - t) % order == 0 for row in combinations(range(m), 3))
            check(6 * count > audit72.K(60, m))


def peaks():
    for m, cutoff in ((40, 318), (41, 336)):
        unused, pair = ex.LIMITS[60, m]
        ceiling = audit72.K(60, m) // 6
        for limit in range(cutoff, ROWS[m][0] + 1, 6):
            check(ex.cap(m, 31, pair, limit, ceiling) <= limit)
        for kind, key, amount, _, _ in ex.models(m, cutoff):
            if kind == "rank":
                if amount >= (324 if m == 40 else 354):
                    pivot(m, key)
                rows = [deletion64.ranks(m, key)]
            else:
                N, x = key
                check(N + x == m)
                if amount >= (324 if m == 40 else 354):
                    check(3 * (x - 3) < 2 * N)
                if m == 41 and amount == 360:
                    check(N == 24 and not tracks68.closed(m, m, N, 60))
                rows = [deletion64.split(N, x, t) for t in range(2)]
            if m == 41:
                check(all(deletion64.surviving(m, r) >= 60 for r in rows))
        if m == 41:
            check({(k, h) for k, h, a, _, _ in ex.models(m, cutoff) if a == 360}
                  == {("rank", 60), ("split", (24, 17))})
            for h in (27, 28):
                check(2 * (572 - 60 - h * (h - 3) // 6) + 54 < h * (60 - h))
    check(audit72.path.circle(60) == 31)
    for m in (27, 28):
        check(ex.LIMITS[60, m][1] <= 60)
        check(ex.cap(m, 27, 60, 54, audit72.path.pure(m) // 6) <= 54)
    check(ex.cap(28, 28, 60, 66, 117) <= 66)
    check(sum((z + 2 * e) % 28 == 0 and (3 * z + 3) % 28 <= 6 and
              (z - e) % 28 not in (0, 1, 27) for z in range(28) for e in range(28)) == 3)
    print("PASS 324 and 360 peaks and circle exclusions")


def verify(charges):
    low, mid = (pop.demand(60, *balance65.prices()[48, r]) for r in (3, 5))
    high = four60.demand()
    four60.small()
    for m, pair in ((21, 41), (22, 41), (23, 41), (24, 41), (25, 45), (26, 53)):
        ex.dense.verify(60, m, 200, pair, 540, m, middle60.chords)
    small64.verify()
    peaks()
    four60.proper()
    for m, (primary, last, other, pairs) in ROWS.items():
        check(max(b for u, d, b in ex.offers(60, m)) == primary)
        if m <= 39:
            check(pop.secondary(60, m, 48, 3, charges, last) == other)
            amount, need = primary + 9 + other, low
        else:
            check(small(m) == other)
            amount, need = (339 if m == 40 else max(348 + 15, 354 + 10, 360 + 5)) + other, mid
        check(amount < need)
        print("PASS small rows", m, amount, "gap", need - amount)
        check(last + len(pairs) == 69 - m)
        for a, bound in enumerate(pairs, last + 1):
            check(ex.bound(60, m, a) == bound)
            if bound <= 366:
                check(87 - m - a <= 21)
                amount, need = bound + 18, low
            elif bound <= 378:
                check(87 - m - a <= 20)
                amount, need = bound + 30, mid
            elif m == 40:
                check(a == 29)
                check(all(p + q <= 390 or p == 324
                          for u, d, p in ex.offers(60, m) for w, e, q in ex.offers(60, a)
                          if 6 * (u + w) <= audit72.K(60, m) + 27 * (a - 9) + 72
                          and 2 * (d + e) <= 31 * 39 + 20 * 28 + 54 - 31 * 20))
                amount, need = max(390 + 48, 396 + 40), high
            else:
                check(m == 41 and a in (27, 28))
                amount = max(336 + 24 + 78, max(348 + 24, 354 + 16, 360 + 8) + 66)
                need = high
            check(amount < need)
            print("PASS large rows", m, a, bound, amount, "gap", need - amount)


if __name__ == "__main__":
    import frontier60

    verify(frontier60.charges)
