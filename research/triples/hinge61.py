"""Single ordinary offer for two cold corners. See hinge61.md."""

import argparse
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path

import centres62 as centre
import exclusive68 as ex
import packs62
import population67
import rays65
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = ((54, 6), (48, 3), (48, 8))
ROWS = {61: (30, 31, 32), 62: (38,)}


def rows():
    for name, row, base, slope in rays65.rows():
        if name.startswith("X ") and row["+freeze3"] < -1:
            check(row["+freeze3"] == -2)
            row["+freeze3"] = -1
        yield name, row, base, slope


def local():
    den, table = rays65.side.read(TABLE, COLUMNS)
    check(not any(table["+support"]))
    for name, row, c, s in rows():
        terms = [(v, table[k]) for k, v in row.items() if v]
        for i, (p, r) in enumerate(COLUMNS):
            paid = sum(v * t[i] for v, t in terms)
            check(16 * paid >= den[i] * (c + (p - 48) * s), name, p, r)
    return {(n, r): population67.demand(n, *(F(table[k][i], den[i]) for k in ("X", "E")))
            for i, (_, r) in enumerate(COLUMNS) for n in ROWS}


def smaller():
    for a in range(29, 33):
        for b in range(24 if a >= 31 else 27, a + 1):
            for k in range(10 if 30 in (a, b) else 9):
                x, y, z = a - k, b - k, 61 - a - b + k
                check(x * y > z * y + 2 * (x + y) + 57 + (k if k < 9 else 0))

    @cache
    def visit(q, total, top, flag, h, limit):
        if q >= 20:
            return 0
        best = 0
        for a in range(24, top + 1):
            for i, amount in enumerate(centre.COST[a]):
                if (a == top and i > flag) or (i and a > limit):
                    continue
                b = h + int(i and a != 30)
                if packs62.load(61, total + a) + comb(b, 2) > 9 * comb(q + 1, 2):
                    continue
                stop = (23 if a >= 31 else 26) if i and a >= 29 else limit
                best = max(best, amount + visit(q + 1, total + a, a, i, b, stop))
        return best
    return F(visit(0, 0, 32, 1, 0, 32), 2)


def verify():
    need = local()
    cap = smaller()
    check(cap == 237 and cap < need[61, 6], cap, need)
    print("PASS through 32 at 61", cap, "demand", need[61, 6])
    m = 38
    for kind, key, cells in centre.boxes.domains(m):
        if kind in ("pair", "circle") or len(cells) < 30:
            continue
        check(len(cells) <= 120)
        check(not any(centre.choices(cells, 474, 6)))
    idx = centre.audit72.labels.PRICES.index(54)
    check(ex.oval68.pair(62, m)[idx] + 16 * 18 <= 16 * 237)
    check(ex.side_boxes.bound(32)[0] <= 16 * 150)
    U = centre.audit72.K(62, m) // 6
    check(all(centre.boxes.expansion(v) >= v + 22 for v in range(30, U + 1)))
    check(U - 66 <= 137 and ex.LIMITS[62, m][1] == 137)
    for q in range(2, 5):
        for sizes in combinations_with_replacement(range(30, 138 - 30 * (q - 1)), q):
            if q == 2 and sum(sizes) > 120 and sum(map(centre.boxes.expansion, sizes)) > U:
                continue
            if sum(sizes) <= 137:
                check(sum(map(centre.grid, sizes)) + 36 <= 474)
    rest = packs62.singles(38, 28)
    check(rest == 54 and 237 + rest < need[62, 6])
    print("PASS smaller secondaries at 38", 237 + rest, "demand", need[62, 6])
    for a in range(29, 34):
        r = 3 if a <= 31 else 8
        cost = ex.bound(62, m, a) + 6 * r + packs62.residual(m, a)
        check(cost < need[62, r], a, cost, need)
        print("PASS two rows at 38", a, cost, "gap", need[62, r] - cost)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--propose", action="store_true")
    if cli.parse_args().propose:
        rays65.propose(rows, TABLE, COLUMNS, {"X": 58, "E": 220})
    verify()
