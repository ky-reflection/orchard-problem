"""A rational price with the single cold offer. See cross61.md."""

import argparse
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

import cross61
import exclusive68 as ex
import hinge61
import narrow62 as prev
import population67
import rays65
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")
ROWS = (39,)


def local():
    den, table = rays65.side.read(TABLE, prev.COLUMNS)
    check(not any(table["+support"]))
    for name, row, base, slope in hinge61.rows():
        paid = sum(v * table[k][0] for k, v in row.items() if v)
        check(80 * paid >= den[0] * (5 * base + 32 * slope), name)
    return population67.demand(62, *(F(table[k][0], den[0]) for k in ("X", "E")))


def pieces():
    U = prev.audit72.K(62, 39) // 6
    check(U == 191 and prev.audit72.path.circle(62) == 32)
    check(ex.side_boxes.bound(32)[0] <= 16 * 150)
    for kind, key, cells in prev.boxes.domains(39):
        if kind in ("pair", "circle") or len(cells) < 80:
            continue
        check(len(cells) <= 128)
        for mask, j in prev.centres62.choices(cells, 300, 6):
            sub = [p for i, p in enumerate(cells) if mask >> i & 1]
            prev.test_box(sub, j, 1328, model=(kind, key), m=39)
            prev.test_box(sub, j, 1570, model=(kind, key), m=39, price=cross61.raw)
    for v in range(21, 129):
        bound = isqrt(12 * v - 4) + 1
        for j in range(bound, 3 * v + 1):
            if v < 80 or 12 * v + 195 - 27 * j <= 300:
                check(prev.raw(v, j) + 120 <= 1328)
                check(cross61.raw(v, j) + 120 <= 1570)
    check(all(prev.boxes.expansion(v) >= v + 19 for v in range(21, U + 1)))
    check(ex.LIMITS[62, 39] == (246, 146))
    for sizes in cross61.sums(146, 21):
        if len(sizes) == 2 and sum(sizes) > 128 and sum(map(prev.boxes.expansion, sizes)) > U:
            continue
        if len(sizes) >= 3 and sum(sizes) > U - 57:
            continue
        if min(sizes) >= 30:
            check(sum(map(prev.grid, sizes)) + 120 <= 1328)
        check(sum(cross61.raw(v, isqrt(12 * v - 4) + 1) for v in sizes) + 120 <= 1570)
    print("PASS both primary prices at 39")


def verify():
    pieces()
    need = local()
    bill = F(1328 + prev.packing(39), 5)
    check(bill == F(1574, 5) < need, bill, need)
    print("PASS smaller secondaries at 39", bill, "demand", need, "gap", need - bill)
    prices = hinge61.local()
    for a in range(29, 33):
        amount = ex.bound(62, 39, a)
        r = 3 if a == 29 else 8
        total = amount + 6 * r
        if a == 32:
            for u, d, p in ex.offers(62, 39):
                for w, e, q in ex.offers(62, a):
                    if u + w <= 307 and d + e <= 610 and p + q > 396:
                        check(q <= 108)
            total = max(396 + 48, 314 + 108 + 24)
        check(total < prices[62, r], a, amount, total)
        print("PASS joint at 39", a, amount, total, "gap", prices[62, r] - total)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--propose", action="store_true")
    if cli.parse_args().propose:
        rays65.propose(hinge61.rows, TABLE, prev.COLUMNS, {"X": 58, "E": 220})
    verify()
