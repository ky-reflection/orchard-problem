"""Prices at four per mark for secondaries meeting a primary of size 42 or more."""

from math import comb

import audit72
import exclusive68
import fan_labels_dense_audit as dense
import four60
import middle60
import outer64
import pivots62
import polyfan_flex_boxes as boxes
import small64
from audit_120 import check

COST = {21: (2, 6), 22: (8, 12), 23: (16, 22), 24: (24, 30),
        25: (34, 40), 26: (46, 48)}
OTHER = {42: 54, 43: 48, 44: 40, 45: 30, 46: 22, 47: 12, 48: 6}


def individual():
    for m, rates in COST.items():
        pair = {25: 45, 26: 53}.get(m, 41)
        dense.verify(60, m, 200, pair, 540, m, middle60.chords)
        peak = pair
        for kind, key, cells in boxes.domains(m):
            if kind == "pair":
                continue
            full = kind == "circle" and key[0] == m
            if full and m >= 23:
                continue
            peak = max(peak, len(cells))
            for box, J in outer64.corners(cells, 21):
                for row, j, five in four60.subsets(box, J, 21, len(box), rates[full]):
                    check(kind == "circle" and key[0] in (22, 24, 25), m, kind, key)
                    marks = 4 if key[0] == 25 else 3
                    check(four60.raw(len(row), j) + 4 * marks <= rates[full])
        check(peak < 63 and 3 * boxes.expansion(21) > audit72.path.pure(m) // 6)
        for v in range(21, peak - 20):
            for w in range(21, peak - v + 1):
                check(outer64.grid(v) + outer64.grid(w) + 24 <= rates[0], m, v, w)
    for N in (11, 12, 13):
        v = N * (N - 5) // 2
        last = (v + 14) // 2
        check(last < 4 * N and four60.raw(v, last + 1) + 24 <= 0)
        cells = [(q, q + d, -2 * q - d) for q in range((last - 1) // 2)
                 for d in range(3, N - 2)]
        for box, J in outer64.corners(cells, 21):
            check(four60.raw(min(v, len(box)), J) + 24 <= COST[2 * N][0])
    check(sum((z + 2 * e) % 22 == 0 and (3 * z + 3) % 22 <= 6 and
              (z - e) % 22 not in (0, 1, 21) for z in range(22) for e in range(22)) == 3)
    for m, price, marks in ((23, 6, 4), (24, 18, 3), (25, 24, 4), (26, 36, 3)):
        small64.circle(m, price, marks)
        check(price + 4 * marks <= COST[m][1])
    check(max(p for _, _, p in exclusive68.offers(60, 27)) + 24 <= 78)
    print("PASS small supports at four per mark", COST)


def proper27():
    """No full circle of order 27. The two-class cutoff is 55."""
    check(exclusive68.LIMITS[60, 27][1] == 55)
    dense.verify(60, 27, 200, 55, 540, 27, middle60.chords)
    check(not any(audit72.path.full(60, 27)))
    check(3 * boxes.expansion(21) > audit72.path.pure(27) // 6)
    check(audit72.K(62, 27) >= audit72.path.pure(27))
    for v in range(21, 37):
        for w in range(21, 58 - v):
            check(outer64.grid(v) + outer64.grid(w) + 24 <= 54)
    check(max(outer64.grid(v) for v in range(21, 35)) + 24 <= 54)
    # A 26-circle has just three possible mark records.
    check(sum((z + 2 * e) % 26 == 0 and (3 * z + 3) % 26 <= 6 and
              (z - e) % 26 not in (0, 1, 25) for z in range(26) for e in range(26)) == 3)
    tests = 0
    for kind, key, cells in boxes.domains(27):
        if kind == "pair" or (kind == "circle" and key[0] == 27):
            continue
        check(len(cells) <= 57)
        for box, J in outer64.corners(cells, 35):
            for row, j, five in four60.subsets(box, J, 35, len(box), 54):
                if kind == "circle":
                    check(key[0] == 26)
                    marks = 3
                elif kind == "rank":
                    check({i for r in row for i in r} == set(range(1, 26)))
                    marks = pivots62.path(27, key, five)
                else:
                    check(kind == "split" and {r[0] for r in row} == set(range(1, key[0] - 1)))
                    marks = pivots62.split(key, five)
                check(four60.raw(len(row), j) + 4 * marks <= 54)
                tests += 1
    check(tests == 212)
    print("PASS nonfull secondary at 27", tests)


def packing(m, skip_full=False):
    best = 0

    def visit(rows, fee):
        nonlocal best
        r = len(rows)
        h = sum(a for a, _ in rows)
        full = sum(b for _, b in rows)
        special = rows.count((22, 1))
        bound = 9 * comb(r, 2) - comb(full, 2) + comb(special, 2)
        used = small64.load(m, 9 * r) + small64.load(60 - m, h - 9 * r)
        if used > bound:
            return
        if fee > OTHER[m]:
            check(m == 42 and r == 5 and h == 110 and special >= 4 and used == 90)
            # Equality needs every outside point on three or four supports.
            # Every full 22 has at least 13 outside, but only 11 even ranks.
            check((h - 9 * r) // (60 - m) >= 3 and 22 - 9 > 11)
            return
        best = max(best, fee)
        for a, rates in COST.items():
            for f, price in enumerate(rates):
                if skip_full and (a, f) == (69 - m, 1):
                    continue
                if not rows or rows[-1] >= (a, f):
                    visit(rows + ((a, f),), fee + price)

    check(9 * (60 - m) < 12 * m)
    visit((), 0)
    return best


def verify():
    individual()
    proper27()
    # The nine-point intersection tests are replayed by opening60.verify.
    for m, expected in OTHER.items():
        check(packing(m) == expected)
    check(packing(45, True) == 24)
    print("PASS secondary packing", OTHER)


if __name__ == "__main__":
    verify()
