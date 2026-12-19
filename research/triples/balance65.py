"""Additional middle-size exclusions using rays65. See rays65.md."""

from fractions import Fraction as F
from functools import cache
from math import comb

import audit72 as audit
import compact60
import polyfan_side as side
import population67 as large
import rays65
from audit_120 import check
from side_boxes_audit import masks

# First new population, last scalar population, last population in this test.
BANDS = {
    60: (27, 37, 37),
    61: (25, 25, 26),
    62: (26, 25, 26),
    63: (40, 44, 45),
    64: (28, 41, 41),
    65: (28, 43, 44),
}


@cache
def prices():
    return rays65.verify()


def bounds(n, original):
    # Each column works in both alternatives, with its own high-line reserve.
    result = list(original(n))
    for (p, r), rates in prices().items():
        if r != 3:
            continue
        i = side.COLUMNS.index((p, r))
        alt = min(large.high(n, p), large.demand(n, *rates))
        result[i] = max(result[i], 16 * alt)
    return tuple(result)


def scalar(n, m, lower, cover):
    upper = min(audit.path.pure(m), audit.K(n, m)) // 6
    top = min(m, n - m + 9)

    def exclude(a, last, lo, hi):
        if cover(n, m, a, last, lo, hi, lower_bounds=lower):
            return True
        if lo == hi:
            return False
        mid = (lo + hi) // 2
        return exclude(a, last, lo, mid) and exclude(a, last, mid + 1, hi)

    if cover(n, 0, 0, m, 0, 0, lower_bounds=lower):
        return "all"
    if cover(n, m, 0, top, 0, upper, lower_bounds=lower):
        return "one"
    check(exclude(0, min(25, top), 0, upper), n, m, "small")
    for a in range(26, top + 1):
        check(exclude(a, min(a, n - m - a + 27), 0, upper), n, m, a)
    return "two"


@cache
def boxes26():
    compact60.local()
    for kind, _, cells in compact60.boxes.domains(26):
        if kind == "pair" or len(cells) < 30:
            continue
        A, B, C = [
            [pair for pair in masks(col) if pair[1].bit_count() >= 30]
            for col in zip(*cells)
        ]
        for a, x in A:
            for b, y in B:
                if (x & y).bit_count() < 30:
                    continue
                for c, mask_c in C:
                    mask = x & y & mask_c
                    j = a + b + c
                    if mask.bit_count() < 30:
                        continue
                    if 24 * mask.bit_count() - 54 * (j - 9) - 168 + 36 <= 78:
                        continue
                    box = [p for i, p in enumerate(cells) if mask >> i & 1]
                    compact60.check_box(box, j, 54, 3, 78)
    # Complete-pair mixed classes were nonpositive in the size-26 scan
    # at P=54 even allowing five halves per mark.
    print("PASS 26 at P=54, lambda=3/2")


def prefixes(n, rates):
    """Prices in halves from size 24, requiring at least 30 sites per row."""
    @cache
    def best(q, total, last):
        if q == n * (n - 1) // 180:
            return 0
        optimum = 0
        for a in range(24, last + 1):
            if sum(i // n for i in range(total + a)) > 9 * comb(q + 1, 2):
                continue
            optimum = max(optimum, rates[a - 24] + best(q + 1, total + a, a))
        return optimum

    return F(best(0, 0, 23 + len(rates)), 2)


def small(n, lower):
    boxes26()
    total = prefixes(n, (9, 18, 39))
    check(total == {61: F(291, 2), 62: 174}[n])
    need = F(lower[side.COLUMNS.index((54, 3))], 16)
    check(total < need)
    print("PASS all rows through size 26", n, total, "gap", need - total)


def edge(n, m, charges):
    k = n - m
    check((n, m) in ((63, 45), (65, 44)))
    old = F(charges(n, m, audit.K(n, m))[1], 16)
    last = k + 9
    if n == 65:
        # Size 30 forces union 65 and intersection nine, hence no
        # contributing third row. Use the high-line column at 5/2.
        check(last == 30 and n - m - last + 27 == 18)
        bill = old + F(charges(n, last, audit.path.pure(last))[1], 16) + 12
        check(bill == 600 and bill < large.high(n, 48, 5))
        last -= 1
    base = old + large.secondary(n, m, 48, 3, charges, last)
    check(base < large.high(n, 48))
    bill = old + 6 + large.secondary(n, m, 48, 5, charges)
    need = large.demand(n, *prices()[48, 5])
    check(bill == {63: 588, 65: 600}[n] and bill < need)
    print("PASS separate ear payment", n, m, base, bill, "gap", need - bill)


def verify(cover, charges, original):
    for n, (start, cut, end) in BANDS.items():
        lower = bounds(n, original)
        for m in range(start, end + 1):
            if m <= cut:
                mode = scalar(n, m, lower, cover)
                print("PASS rays", n, m, mode)
            elif m == 26:
                small(n, lower)
            else:
                edge(n, m, charges)


if __name__ == "__main__":
    import frontier60

    verify(frontier60.cover, frontier60.charges, frontier60.demand)
