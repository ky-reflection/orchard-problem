"""Remove one or two large rows at 62. See pivots62.md."""

from fractions import Fraction as F
from functools import cache
from math import comb

import balance65
import centres62
import exclusive68 as ex
import pivots62
import population67
from audit_120 import check

ROWS = {34: (120, (294, 318, 330)), 35: (105, (300, 318, 336, 354, 372)),
        36: (81, (312, 324, 336, 354, 372, 378))}


@cache
def load(n, h):
    check(0 <= h and (n > 0 or h == 0))
    return sum(i // n for i in range(h))


def singles(m, last):
    # The light price of a 26-row is now 18.
    prices = dict(centres62.COST)
    prices[26] = pivots62.COST[26], prices[26][1]
    check(9 * 62 <= m * 24)

    @cache
    def go(q, h, top, flag, full, big):
        if q == 21:
            return 0
        best = 0
        for a in range(24, top + 1):
            for heavy, fee in enumerate(prices[a]):
                if top == a and heavy > flag:
                    continue
                b = big + heavy * (a >= 30)
                c = full + heavy * (a != 30)
                w = q + 1
                if b > 1:
                    continue
                used = load(m, 9 * w) + load(62 - m, h + a - 9 * w)
                if used + comb(c, 2) > 9 * comb(w, 2):
                    continue
                best = max(best, fee + go(w, h + a, a, heavy, c, b))
        return best

    return F(go(0, 0, last, 1, 0, 0), 2)


@cache
def minimum(m, a, k, q, H):
    # Balance within the four cells of the two largest sets.
    x, y, z = m - k, a - k, 62 - m - a + k
    best = 9 * comb(q, 2) + 1
    for common in range(min(k * q, 18 * q + z * q - H) + 1):
        cap = 9 * q - common
        for outside in range(max(0, H - 18 * q + common), z * q + 1):
            rest = H - common - outside
            base = load(k, common) + load(z, outside)
            for left in range(max(0, rest - cap), min(cap, rest) + 1):
                best = min(best, base + load(x, left) + load(y, rest - left))
    return best


def residual(m, a):
    if m + a >= 68:
        return 0
    check(m + a in (66, 67))
    best = 0
    for k in range(m + a - 62, 10):
        # A prefix of the 23-rows followed by the 22-rows.
        # Thirteen rows of size at least 22 never fit.
        check(minimum(m, a, k, 13, 13 * 22) > 9 * comb(13, 2))
        for r in range(13):
            if minimum(m, a, k, r, 23 * r) > 9 * comb(r, 2):
                break
            for s in range(13 - r):
                if minimum(m, a, k, r + s, 23 * r + 22 * s) > 9 * comb(r + s, 2):
                    break
                best = max(best, 24 * r + 9 * s)
    return F(best, 2)


def verify(charges):
    pivots62.verify()
    need = {r: population67.demand(62, *balance65.prices()[48, r]) for r in (3, 5)}
    large = population67.demand(62, *centres62.local())
    check(large == F(233713, 896))
    for a, fee in ((22, 72), (23, 192)):
        check(charges(62, a, ex.audit.path.pure(a))[1] == fee)
    for m, (cost, pairs) in ROWS.items():
        rest = singles(m, 65 - m)
        amount = F(pivots62.COST[m], 2) + rest
        check(rest == cost and amount < large)
        print("PASS small secondaries", m, rest, "total", amount, "gap", large - amount)
        check(len(pairs) == min(m, 71 - m) + m - 65)
        for a, raw in enumerate(pairs, 66 - m):
            check(ex.bound(62, m, a) == raw)
            r = 5 if raw > 366 else 3
            check(r == 3 or 89 - m - a < 21)
            extra = residual(m, a)
            total = raw + 6 * r + extra
            check(total < need[r], m, a, total, need[r])
            print("PASS two rows", m, a, raw, extra, "total", total, "gap", need[r] - total)


if __name__ == "__main__":
    import frontier60

    verify(frontier60.charges)
