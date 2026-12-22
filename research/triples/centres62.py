"""Closed-circle centres, disjoint cross pairs and the price 3. See centres62.md."""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt
from pathlib import Path

import audit72
import compact60
import fan_labels_dense_audit as dense
import middle60
import polyfan_flex_boxes as boxes
import polyfan_side as side
import population67
import rays65
from audit_120 import check
from side_boxes_audit import masks

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = ((54, 6),)
BANDS = {61: range(27, 29), 62: range(28, 34)}
# Half units. Only a full circle can exceed the first entry.
COST = {
    24: (6, 18),
    25: (24, 30),
    26: (39, 48),
    27: (60, 90),
    28: (84, 96),
    29: (114, 132),
    30: (141, 162),
    31: (174, 204),
    32: (207, 240),
    33: (252, 0),
}
PAIRS = {27: 55, 28: 60, 29: 66, 30: 73, 31: 80, 32: 87}
FULL = {27: 6, 28: 3, 29: 4, 30: 3, 31: 4, 32: 3}


@cache
def local():
    den, table = side.read(TABLE, COLUMNS)
    check(not any(table["+support"]))
    tests = 0
    for name, v, c, s in rays65.rows():
        got = sum(a * table[k][0] for k, a in v.items() if a)
        check(16 * got >= den[0] * (c + 6 * s), name)
        tests += 1
    check(tests == 27179)
    compact60.small()
    print("PASS centre column", tests, "inequalities")
    return F(table["X"][0], den[0]), F(table["E"][0], den[0])


def grid(v):
    return 12 * v - 84 - 27 * (isqrt(12 * v - 4) + 1 - 9)


def choices(cells, limit, marks, *, mixed=False):
    pools = [[z for z in masks(col) if z[1].bit_count() >= 30] for col in zip(*cells)]
    if mixed:
        # The least q of the selected piece is zero.
        pools[0] = [z for z in pools[0] if z[1] & 1]
    A, B, C = sorted(pools, key=len)
    for a, u in A:
        for b, v in B:
            uv = u & v
            if uv.bit_count() < 30:
                continue
            for c, w in C:
                mask = uv & w
                num = mask.bit_count()
                j = a + b + c
                if num >= 30 and 12 * num - 84 - 27 * (j - 9) + 6 * marks > limit:
                    yield mask, j


def one(m, kind, key, cells):
    if len(cells) < 30:
        return
    basic, large = COST.get(m, (0, 0))
    cap = basic
    marks = 6
    centre = False
    if kind == "circle":
        h, t = key
        check(h == m)
        marks = min(6, sum(
            (z + 2 * e - t) % h == 0 and (3 * z - t + 3) % h <= 6
            and (z - e) % h not in (0, 1, h - 1)
            for z in range(h) for e in range(h)
        ))
        if h in FULL:
            check(marks <= FULL[h])
        cap = large
        centre = h in (24, 27) and t == 0
        if centre:
            check((0, 0, 0) in cells)
    limit = basic if centre else cap
    for mask, J in choices(cells, limit, marks):
        pts = [p for i, p in enumerate(cells) if mask >> i & 1]
        for size in range(len(pts), 29, -1):
            if 12 * size - 84 - 27 * (J - 9) + 6 * marks <= limit:
                break
            for selected in combinations(pts, size):
                if sum(len(set(col)) for col in zip(*selected)) != J:
                    continue
                d = boxes.degrees(set(selected))
                j = 3 * size - sum(i * u for i, u in d.items()) // 2
                check(j >= J)
                bill = 12 * size - 84 - 27 * (j - 9) + 6 * min(marks, d[5])
                check(bill <= cap, m, kind, key, size, j, bill)
                if centre and bill > basic:
                    check((0, 0, 0) in selected, m, size, j)


def mixed():
    for n in range(11, 17):
        peak = n * (n - 5) // 2
        last = 9 + (12 * peak - 84 + 36) // 27
        check(last < 4 * n)
        cells = [(q, q + d, -2 * q - d) for q in range((last - 1) // 2)
                 for d in range(3, n - 2)]
        cap = COST.get(2 * n, (0, 0))[0]
        for mask, j in choices(cells, cap, 6, mixed=True):
            v = min(peak, mask.bit_count())
            check(12 * v - 84 - 27 * (j - 9) + 36 <= cap)
    print("PASS mixed strips")


def several(m, peak, other):
    if m == 33:
        # The only class larger than 94 uses a 32-circle. Allow
        # its three marks for two pieces. For three or more distinct
        # classes use expansion, at least 22 beyond each class size.
        dense.verify(62, m, 200, 94, 500, m, middle60.chords)
        check(peak == 100 and boxes.expansion(30) == 52)
        check(audit72.path.pure(m) // 6 - 3 * 22 <= 100)
        for sizes in combinations_with_replacement(range(30, 71), 2):
            if sum(sizes) <= 100:
                marks = 3 if sum(sizes) > 94 else 6
                check(sum(map(grid, sizes)) + 6 * marks <= COST[m][0])
        for sizes in combinations_with_replacement(range(30, 41), 3):
            if sum(sizes) <= 100:
                check(sum(map(grid, sizes)) + 36 <= COST[m][0])
        return
    pair = PAIRS.get(m, 59)
    if m <= 26:
        check(peak < 60 and 2 * boxes.expansion(30) > audit72.path.pure(m) // 6)
        return
    for n in BANDS:
        if m <= max(BANDS[n]):
            dense.verify(n, m, 200, pair, 500, m, middle60.chords)
    check(3 * boxes.expansion(30) > audit72.path.pure(m) // 6)
    check(pair < 90 and pair <= peak < 120)
    for v in range(30, peak - 29):
        for w in range(30, min(v, peak - v) + 1):
            amount = grid(v) + grid(w)
            # If in different classes or not on the full m-circle,
            # use the largest size remaining after that circle is omitted.
            if v + w <= max(pair, other):
                check(amount + 36 <= COST[m][0], m, v, w)
            check(amount + 6 * FULL[m] <= COST[m][1], m, v, w)
            if m == 27:
                check(amount + 36 <= COST[m][0])
            for u in range(30, min(w, peak - v - w) + 1):
                check(amount + grid(u) + 36 <= COST[m][0])


def prices():
    previous = 0
    check(33 * 29 > 29 * 28 + 2 * 33 + 58)
    for m in range(12, 34):
        peak = other = previous
        for kind, z, cells in boxes.domains(m):
            if kind == "pair":
                continue
            if kind == "circle":
                if z[0] != m or m == 33 or z[1] > int(m % 3 == 0):
                    continue
            else:
                if m == 33:
                    check(len(cells) <= 94)
                other = max(other, len(cells))
            peak = max(peak, len(cells))
            one(m, kind, z, cells)
        several(m, peak, other)
        previous = peak
        if m in COST:
            # At 28 use the underlying 27-circle itself for an
            # exceptional single piece above the light price.
            if m != 28:
                check(COST.get(m - 1, (0, 0))[1] <= COST[m][0])
            print("PASS centre cost", m, COST[m], "class sizes", other, peak)
    mixed()


def nines():
    # At order 30 we will instead use the cross-pair obstruction.
    records = defaultdict(set)
    for n in (23, *COST):
        if n in (30, 33):
            continue
        for t in range(1 + int(n % 3 == 0)):
            pairs = [[1 << ((t - a - b) % n) for b in range(n)] for a in range(n)]
            tangent = [(t - 2 * a) % n for a in range(n)]
            for front in combinations(range(n - 1), 8):
                z = (3 * t - sum(front)) % n
                if z <= front[-1]:
                    continue
                row = front + (z,)
                mask = sum(1 << i for i in row)
                b = sum(tangent[i] != i and mask >> tangent[i] & 1 for i in row)
                hits = sum(bool(mask & pairs[i][j]) for i, j in combinations(row, 2))
                if hits < 27:
                    continue
                check((hits - b) % 3 == 0)
                T = (hits - b) // 3
                if T == 10:
                    check(n in (24, 27) and t == 0)
                    triples = [u for u in combinations(row, 3) if sum(u) % n == t]
                    check([i for i in row if sum(i in u for u in triples) == 4]
                          == [0, n // 3, 2 * n // 3])
                records[T].add((n, t, b))
    for T, group in records.items():
        for a, b in combinations_with_replacement(group, 2):
            if 3 * T + a[2] + b[2] >= 36:
                check(T == 10)
    print("PASS nine shared points", sorted(records))


def cross():
    for a in range(30, 33):
        for b in range(a, 33):
            for k in range(10):
                x, y, z = a - k, b - k, 62 - a - b + k
                if z >= 0:
                    check(x * y > z * min(x, y) + 2 * (a + b) + 58)
    print("PASS at most one full circle of size at least 30")


def packing(n, top):
    @cache
    def best(q, H, last, flag, b, big):
        if q >= n * (n - 1) // 180:
            return 0
        high = 0
        for m in range(24, last + 1):
            q1, h = q + 1, H + m
            for i, amount in enumerate(COST[m]):
                if not amount or (m == last and i > flag):
                    continue
                big1 = big + int(i and m >= 30)
                c = b + int(i and m != 30)
                if big1 > 1 or sum(x // n for x in range(h)) + comb(c, 2) > 9 * comb(q1, 2):
                    continue
                high = max(high, amount + best(q1, h, m, i, c, big1))
        return high

    return F(best(0, 0, top, 1, 0, 0), 2)


def verify():
    rates = local()
    prices()
    nines()
    cross()
    for n, band in BANDS.items():
        total = packing(n, max(band))
        need = population67.demand(n, *rates)
        check(total == {61: 198, 62: F(519, 2)}[n] and total < need)
        print("PASS centre total", n, total, "need", need, "gap", need - total)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--propose", action="store_true")
    if cli.parse_args().propose:
        rays65.propose(path=TABLE, columns_to_solve=COLUMNS, objective={"X": 58, "E": 220})
    verify()
