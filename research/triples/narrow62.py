"""A rational boundary price for 37 smooth originals at 62. See narrow62.md."""

import argparse
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt
from pathlib import Path

import audit72
import balance65
import centres62
import exclusive68 as ex
import four60
import middle60
import packs62
import pivots62
import polyfan_flex_boxes as boxes
import population67
import rays65
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = ((F(272, 5), 8),)
ROWS = (37,)
# Fifths, before rounding. The second column requires a full circle.
FEES = {23: (0, 14), 24: (24, 54), 25: (64, 88), 26: (110, 128),
        27: (162, 246), 28: (226, 246), 37: (1005, 0)}


def local():
    den, data = rays65.side.read(TABLE, COLUMNS)
    check(not any(data["+support"]))
    for name, row, base, slope in rays65.rows():
        paid = sum(v * data[k][0] for k, v in row.items() if v)
        check(80 * paid >= den[0] * (5 * base + 32 * slope), name)
    return population67.demand(62, *(F(data[k][0], den[0]) for k in ("X", "E")))


def raw(v, j):
    return 30 * v - 68 * (j - 9) - 210


def grid(v):
    return raw(v, isqrt(12 * v - 4) + 1)


def test_box(points, j, target, marks=6, model=None, low=30, high=None, *, m=37, price=raw,
             unit=20, actual=False):
    v = len(points)
    top = min(high, v) if high is not None else v
    if price(top, j) + unit * marks <= target:
        return
    index = {p: 1 << i for i, p in enumerate(points)}
    adj = [sum(index.get((x + a, y + b, z + c), 0) for a, b, c in boxes.MOVES)
           for x, y, z in points]
    for size in range(top, low - 1, -1):
        if price(size, j) + unit * marks <= target:
            break
        for drop in combinations(range(v), v - size):
            mask = (1 << v) - 1 - sum(1 << i for i in drop)
            degrees = [(adj[i] & mask).bit_count() if mask >> i & 1 else 0 for i in range(v)]
            count = 3 * size - sum(degrees) // 2
            if price(size, max(j, count)) + unit * marks <= target:
                continue
            if count < j:
                # Some extreme or intermediate level is missing.
                sub = [p for i, p in enumerate(points) if mask >> i & 1]
                check(sum(len(set(col)) for col in zip(*sub)) < j)
                continue
            if price(size, count) + unit * min(marks, degrees.count(5)) <= target:
                continue
            sub = [p for i, p in enumerate(points) if mask >> i & 1]
            if sum(len(set(col)) for col in zip(*sub)) != j:
                continue
            check(model is not None, size, j, degrees.count(5))
            kind, key = model
            if kind == "rank":
                check(actual or {i for p in sub for i in p} == set(range(1, m - 1)))
                bound = pivots62.path
            else:
                check(kind == "split")
                check(actual or {p[0] for p in sub} == set(range(1, key[0] - 1)))
                bound = lambda m, z, cells: pivots62.split(z, cells)
            five = [p for p, d in zip(points, degrees) if d == 5]
            check(price(size, count) + unit * bound(m, key, five) <= target, key, size, count)
            if price(size, count + 1) + 6 * unit > target:
                check(price(size, count + 1) + unit * bound(m, key, sub) <= target)


def small():
    for j in range(10, 21):
        for a in range(2, j // 3 + 1):
            for b in range(a, (j - a) // 2 + 1):
                for t in range((j - 3) // 2 + 1):
                    box = [(x, y, t - x - y) for x in range(a) for y in range(b)
                           if 0 <= t - x - y < j - a - b]
                    test_box(box, j, 0, low=8, high=29)
    check(raw(29, 21) + 120 <= 0)
    print("PASS sites through 29")


def singles(m):
    light, heavy = FEES.get(m, (0, 0))
    peak = 0
    for kind, key, cells in boxes.domains(m):
        if kind == "pair":
            continue
        if kind == "circle" and (key[0] > 32 or key[1] > int(key[0] % 3 == 0)):
            continue
        peak = max(peak, len(cells))
        if kind == "circle" and key[0] != m:
            if m == 37:
                # Smaller circles at 37 already fit the price at P=48.
                continue
            check(max(FEES.get(key[0], (0, 0))) <= light or (m, key[0]) == (28, 27))
            continue
        if len(cells) < 30:
            continue
        cap, marks = light, 6
        if kind == "circle":
            cap = heavy
            marks = min(6, sum((z + 2 * e - key[1]) % m == 0 and
                               (3 * z - key[1] + 3) % m <= 6 and
                               (z - e) % m not in (0, 1, m - 1)
                               for z in range(m) for e in range(m)))
        for mask, j in centres62.choices(cells, light // 3 - 100, 6):
            box = [p for i, p in enumerate(cells) if mask >> i & 1]
            test_box(box, j, cap, marks, (kind, key) if m == 37 else None)
            if kind == "circle" and m in (24, 27) and key[1] == 0:
                test_box([p for p in box if p != (0, 0, 0)], j, light, marks)
    return peak


def mixed():
    for n in range(11, 15):
        v = n * (n - 5) // 2
        last = 9 + (30 * v - 210 + 120) // 68
        check(last < 4 * n)
        cells = [(q, q + d, -2 * q - d) for q in range((last - 1) // 2)
                 for d in range(3, n - 2)]
        cap = FEES.get(2 * n, (0, 0))[0]
        for mask, j in centres62.choices(cells, -120, 6, mixed=True):
            check(raw(min(v, mask.bit_count()), j) + 120 <= cap)


def several(m, peak):
    cap = FEES.get(m, (0, 0))[0]
    U = min(audit72.path.pure(m), audit72.K(62, m)) // 6
    if m <= 26:
        check(peak < 60 and U < 2 * boxes.expansion(30))
        return
    S = {27: 55, 28: 60, 37: 128}[m]
    ex.dense.verify(62, m, 200, S, 500, m, middle60.chords)
    check(all(boxes.expansion(v) >= v + 22 for v in range(30, U + 1)))
    check(U - 66 <= max(S, peak))
    limit = max(S, peak)
    for q in range(2, limit // 30 + 1):
        for sizes in combinations_with_replacement(range(30, limit - 30 * (q - 1) + 1), q):
            if sum(sizes) > limit:
                continue
            if q == 2 and sum(sizes) > peak and sum(map(boxes.expansion, sizes)) > U:
                continue
            marks = 3 if m == 28 and sum(sizes) > 64 else 6
            check(sum(map(grid, sizes)) + 20 * marks <= cap, m, sizes)


def packing(m=37):
    @cache
    def visit(q, total, top, flag, b):
        best = 0
        if q >= 21:
            return best
        for a in range(23, top + 1):
            for i, cost in enumerate(FEES[a]):
                if not cost or (a == top and i > flag):
                    continue
                w = q + 1
                load = packs62.load(m, 9 * w) + packs62.load(62 - m, total + a - 9 * w)
                if load + comb(b + i, 2) <= 9 * comb(w, 2):
                    best = max(best, cost + visit(w, total + a, a, i, b + i))
        return best
    return visit(0, 0, 28, 1, 0)


def verify():
    demand = local()
    small()
    mixed()
    for m in (*range(12, 29), 37):
        peak = singles(m)
        several(m, peak)
        if m >= 23:
            print("PASS narrow boxes", m, peak)
    check(audit72.path.circle(62) == 32)
    check(ex.side_boxes.bound(32)[0] <= 150 * 16)
    bill = F(1005 + packing(), 5)
    check(bill == F(1393, 5) < demand, bill, demand)
    print("PASS smaller secondaries", bill, demand, "gap", demand - bill)
    low = population67.demand(62, *balance65.prices()[48, 3])
    high = four60.demand() + 62 * 61 - 60 * 59 - 4 * (66 - F(29645, 5924))
    for a in range(29, 35):
        total = ex.bound(62, 37, a)
        if total <= 366:
            cost, need = total + 18 + packs62.residual(37, a), low
        else:
            check(89 - 37 - a < 21)
            cost, need = total + 48, high
        check(cost < need, a, cost, need)
        print("PASS two rows at 62", 37, a, total, cost, "gap", need - cost)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--propose", action="store_true")
    if cli.parse_args().propose:
        rays65.propose(path=TABLE, columns_to_solve=COLUMNS, objective={"X": 58, "E": 220})
    verify()
