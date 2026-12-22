"""Secondaries of size through 26 for the size-44 case. See last64.md."""

from functools import cache
from itertools import combinations
from math import comb

import fan_labels_dense_audit as dense
import middle60
import outer64
import polyfan_flex_boxes as boxes
import side_boxes
from audit_120 import check

# Half units. The first entry applies unless the whole support is a
# closed circle. A proper support of size 21 need not be counted.
COST = {21: (0, 3), 22: (10, 15), 23: (22, 32), 24: (39, 51), 25: (58, 68), 26: (80, 87)}


def small_box(cells, j, cap):
    v = len(cells)
    raw = 12 * v - 24 * j + 132
    if raw + 30 <= cap:
        return
    # One more chain or two omitted sites suffice.
    check(raw + 30 - 24 <= cap)
    for u in (v, v - 1):
        if u < 21 or raw + 30 - 12 * (v - u) <= cap:
            continue
        for sub in combinations(cells, u):
            d = boxes.degrees(set(sub))
            if sum(k * count for k, count in d.items()) == 6 * u - 2 * j:
                check(raw - 12 * (v - u) + 5 * min(6, d[5]) <= cap)


def small():
    for m in range(21, 25):
        # Single size is checked on the actual domains below.
        dense.verify(64, m, 200, 41, 500, m, middle60.chords)
        for kind, key, cells in boxes.domains(m):
            full = kind == "circle" and key[0] == m
            if kind == "pair" or (full and m == 24):
                continue
            check(len(cells) < 42)
            for box, j in outer64.corners(cells, 21):
                small_box(box, j, COST[m][full])
    for N in (11, 12):
        peak = N * (N - 5) // 2
        high = (peak + 13) // 2
        check(high < 4 * N)
        cells = [(q, q + d, -2 * q - d) for q in range((high - 1) // 2)
                 for d in range(3, N - 2)]
        for box, j in outer64.corners(cells, 21):
            raw = 6 * min(peak, len(box)) - 12 * j + 66
            check(raw < -12 or raw == -12 and j <= 17)
    print("PASS prices on supports through 24")


def circle(m, price, marks):
    check(side_boxes.bound(m)[0] <= price * 16)
    for t in range(1 + int(m % 3 == 0)):
        pairs = [
            (z, e) for z in range(m) for e in range(m)
            if (z + 2 * e - t) % m == 0 and (3 * z - t + 3) % m <= 6
            and (z - e) % m not in (0, 1, m - 1)
        ]
        check(len(pairs) <= marks)
    if m in COST:
        check(2 * price + 5 * marks == COST[m][1])


@cache
def nine(n, t):
    """A ninth member is prescribed by the divisor sum."""
    peak = count = 0
    target = tuple((t - 2 * i) % n for i in range(n))
    for first in combinations(range(n), 8):
        last = (3 * t - sum(first)) % n
        if last <= first[-1]:
            continue
        row = first + (last,)
        tangent = sum(target[x] != x and target[x] in row for x in row)
        # A non-tangent completion in the row accounts for one of 3T pairs.
        score = 2 * tangent
        for i, j in combinations(row, 2):
            h = (t - i - j) % n
            score += h != i and h != j and h in row
        peak = max(peak, score)
        if score >= 36:
            check(n == 22 and score == 36 and tangent == 6 and all(x % 2 == 0 for x in row))
            count += 1
    return peak, count


def load(n, total):
    q, r = divmod(total, n)
    return n * comb(q, 2) + q * r


def packing():
    # Use sorted (size, full) pairs, with the full ones first in a tie.
    choices = sorted((m, f) for m in COST for f in range(2) if COST[m][f])
    over = []

    def visit(rows, fee):
        r = len(rows)
        full = sum(b for _, b in rows)
        special = rows.count((22, 1))
        h = sum(m for m, _ in rows)
        cap = 9 * comb(r, 2) - comb(full, 2) + comb(special, 2)
        slack = cap - load(44, 9 * r) - load(20, h - 9 * r)
        if slack < 0:
            return
        if fee > 126:
            over.append(fee)
            if rows[0] == (25, 0):
                check(r == 6 and h == 135 and all(m == 22 for m, _ in rows[1:]))
                # Each 22 must include all four outside points missed by the 25.
                check(16 + 13 - 20 == 9)
                check(load(44, 54) + 4 * comb(5, 2) + load(16, 61) > cap)
            else:
                check(h == 22 * r and r == 9 and special >= 8 and slack == 2)
                check(11 * (special - slack) > 64)
        for m, f in choices:
            if rows and (m, f) > rows[-1]:
                break
            visit(rows + ((m, f),), fee + COST[m][f])

    visit((), 0)
    check(sorted(over) == [128, 130, 133, 135])
    print("PASS exclusions above 63 in half units", sorted(over))


def verify():
    small()
    outer64.secondary(25, 29, 45)
    outer64.secondary(26, 40, 53)
    for n, cost, marks in ((24, 18, 3), (25, 24, 4), (26, 36, 3)):
        circle(n, cost, marks)
    scores = [
        nine(n, t) for n in range(21, 27) for t in range(1 + int(n % 3 == 0))
    ]
    check(scores == [(32, 0), (33, 0), (36, 5), (32, 0), (33, 0), (35, 0), (32, 0), (32, 0)])
    print("PASS divisors of nine common points", scores)
    packing()


if __name__ == "__main__":
    verify()
