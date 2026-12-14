"""Necessary conditions only at (62,25). See order61.md."""

from fractions import Fraction as F
from itertools import combinations
from math import comb

import circle68
import compact60 as base
import order61
from audit_120 import check


def load(h):
    a, b = divmod(h, 62)
    return (62 - b) * comb(a, 2) + b * comb(a + 1, 2)


def verify():
    # Reuse the full-24 pair tests and the price column of order61.
    # The 25-site box bounds are checked by compact60.local().
    check(base.BOUNDS[60][1][0] == 44 and base.BOUNDS[62][0] == (0, 18))
    check(base.COLUMNS[2] == (54, 3))
    base.high_line(62, 2, 100)
    # Possible pivot/tangent pairs on a full 25-circle. The tangent
    # and its two nearest neighbours must all be distinct from the pivot.
    pivots = [
        (x, e)
        for x in range(25)
        for e in range(25)
        if (x + 2 * e) % 25 == 0
        and (3 * x + 3) % 25 <= 6
        and (x - e) % 25 not in (0, 1, 24)
    ]
    check(pivots == [(1, 12), (8, 21), (17, 4), (24, 13)])
    rates = []
    for cap in (44, 52):
        best = 0
        for u in range(-60, 25, 6):
            for s in range(7):
                if u + 10 * s > cap:
                    continue
                check(u + 6 * s <= 36)
                best = max(best, F(u + 2 * order61.R * s - 10 * (order61.P - 54), 4))
        rates.append(best)
    check(rates == [F(463, 44), F(135, 11)])
    # Fourteen 25-rows are impossible even before excluding high lines.
    check(load(350) > 9 * comb(14, 2))
    check(62 * 61 // 180 == 21 and 13 * 9 + 8 * F(9, 2) < base.demand(62, 2) + 100)
    for n in (25, 26):
        for k in (7, 8):
            peak, rows = circle68.shared(n, 0, k, 21)
            check(peak == (20 if k == 7 else 26))
            if (n, k) == (25, 8):
                check(
                    all(
                        sum(sum(t) % 25 == 0 for t in combinations(row, 3)) < 7
                        for row in rows
                    )
                )
    # Full pairs meet in <=7, two full 25s in <=6.
    check(load(168) > 7 * comb(7, 2))
    check(load(125) > 6 * comb(5, 2))
    check(load(146) > 7 * comb(6, 2))
    den, t = base.side.read(order61.TABLE, order61.COL)
    f = base.audit.defect(62)
    need = 62 * 61 - 2 * f - F(f * t["X"][0] + 4 * (f - 3) * t["E"][0], den[0])
    check(need == F(482380, 5401))
    best = max(
        (b - a) * F(603, 88) + a * rates[1] + 3 * rates[0]
        for b in range(7)
        for a in range(min(4, b) + 1)
        if b < 6 or a < 2
    )
    check(best == F(7701, 88) < need)
    print(
        "PASS necessary at 62,25: no high lines and at least four nonfull 25 rows",
        best,
        need,
    )


if __name__ == "__main__":
    order61.verify()
    verify()
