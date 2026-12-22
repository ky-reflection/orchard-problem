"""Two charges for almost saturated intersections at 61. See overlap61.md."""

from functools import cache
from itertools import combinations_with_replacement
from math import comb

import audit_pivots62
import balance65
import centres62 as centre
import exclusive68 as ex
import pivots62
import population67
import side_boxes
import small64
from audit_120 import check

ROWS = (29,)
COST = {m: centre.COST[m] for m in range(24, 30)}
COST[29] = (102, 132)  # half units
ONLY = ((29, 1), (29, 0), (29, 0), (28, 0))


def sharpen():
    # The pivot test uses the weaker occupancy ceiling at 62.
    check(centre.audit72.K(61, 29) <= centre.audit72.K(62, 29))
    tests = 0
    for kind, key, cells in centre.boxes.domains(29):
        if kind in ("pair", "circle") or len(cells) < 30:
            continue
        check(len(cells) <= 70)
        for mask, j in centre.choices(cells, 102, 6):
            pivots62.check_box(29, kind, key, cells, mask, j, cap=102)
            tests += 1
    check(tests > 0)
    audit_pivots62.shapes(((29, 102),))
    check(max(COST[28]) <= 102)
    check(3 * centre.boxes.expansion(30) > centre.audit72.path.pure(29) // 6)
    for a, b in combinations_with_replacement(range(30, 41), 2):
        if a + b <= 70:
            check(centre.grid(a) + centre.grid(b) + 36 <= 102)
    print("PASS smaller light price at 29", tests, "boxes")


def packing():
    for m in (27, 28, 29):
        for k in range(9):
            x, y, z = 29 - k, m - k, 61 - 29 - m + k
            check(x * y > z * y + 2 * (x + y) + k + 57)
    demand = population67.demand(61, *centre.local())
    choices = sorted(((m, i) for m in COST for i in range(2)), reverse=True)

    @cache
    def best(q, total, start, heavy, large):
        ans = 0
        if q == 20:
            return ans
        for j in range(start, len(choices)):
            m, i = choices[j]
            if i and large and m >= 27:
                continue
            if small64.load(61, total + m) + comb(heavy + i, 2) > 9 * comb(q + 1, 2):
                continue
            tail = best(q + 1, total + m, j, heavy + i, large or (i and m == 29))
            ans = max(ans, COST[m][i] + tail)
        return ans

    def visit(rows, total, start, heavy, large, cost):
        if cost >= 2 * demand:
            yield rows
            return
        if cost + best(len(rows), total, start, heavy, large) < 2 * demand:
            return
        for j in range(start, len(choices)):
            m, i = choices[j]
            if i and large and m >= 27:
                continue
            if small64.load(61, total + m) + comb(heavy + i, 2) > 9 * comb(len(rows) + 1, 2):
                continue
            yield from visit(rows + ((m, i),), total + m, j, heavy + i,
                             large or (i and m == 29), cost + COST[m][i])

    check(list(visit((), 0, 0, 0, False, 0)) == [ONLY])
    check(small64.load(61, 115 + 22) > 9 * comb(5, 2))
    print("PASS unique prefix", ONLY, "demand", demand)


def second_price():
    # Omit only the entire m-circle. The complete mixed pair is separate.
    for m, limit in ((28, 54), (29, 72)):
        S = centre.PAIRS[m]
        centre.dense.verify(61, m, 200, S, 500, m, centre.middle60.chords)
        for kind, key, cells in centre.boxes.domains(m):
            if kind == "pair" or (kind == "circle" and key[0] == m):
                continue
            check(ex.price(tuple(cells), limit) == limit)
        U = centre.audit72.path.pure(m) // 6
        check(ex.cap(m, m - 1, S, limit, U) <= limit)
        idx = centre.audit72.labels.PRICES.index(48)
        check(centre.audit72.path.full(61, m)[idx] <= 16 * limit)
    check(side_boxes.bound(29)[0] <= 16 * 84)
    cost = 84 + 2 * 72 + 54 + 4 * 9
    demand = population67.demand(61, *balance65.prices()[48, 3])
    check(cost == 318 and cost < demand)
    print("PASS four rows at 61", cost, "demand", demand, "gap", demand - cost)


def verify():
    sharpen()
    packing()
    second_price()


if __name__ == "__main__":
    verify()
