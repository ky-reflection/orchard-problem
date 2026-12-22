"""Oriented local check, forward prices and independent incidence packing at 60."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb

import audit_exclusive68 as joint
import audit_middle64
import audit_pivots62 as pivots
import audit_population67 as pop
import audit_rays65
import outer64
import polyfan_side_audit as side
from audit_120 import check


class Audit(audit_rays65.Audit):
    filename = "four60.csv"
    columns = [(48, 8)]


def intervals():
    for kind, key, data in pivots.domains(28):
        for box, j in outer64.corners(data, 43):
            if len(box) - 2 * j <= -4:
                continue
            check(len(box) - 2 * j <= -2)
            for drop in [None, *box]:
                v = len(box) - int(drop is not None)
                if v - 2 * j <= -4:
                    break
                sub = box - {drop}
                if sum(len(set(col)) for col in zip(*sub)) < j:
                    continue
                degree = {p: sum(sum(abs(a - b) for a, b in zip(p, q)) == 2 for q in sub)
                          for p in sub}
                if sum(degree.values()) != 6 * v - 2 * j:
                    continue
                five = [p for p in sub if degree[p] == 5]
                if 6 * (v - 2 * j) + 4 * min(6, len(five)) <= 0:
                    continue
                z = tuple(sorted({i for p in five for i in data[p]}))
                check(6 * (v - 2 * j) + 4 * pivots.marks(28, kind, key, z) <= 0)
    print("PASS secondary windows")


def deletions():
    for t in range(56, 65):
        rows = [(i, j, t - i - j) for i, j in combinations(range(41), 2) if j < t - i - j < 41]
        audit_middle64.minimum(41, rows, 60)
    for N in range(22, 27):
        for t in range(2):
            rows = [(i, j, N + z) for i in range(N) for z in range(41 - N)
                    for j in [(t - i - z) % N] if i < j]
            audit_middle64.minimum(41, rows, 60)
    # Sample every critical circumference and each open interval.
    for twice in range(81, 121):
        if twice % 2 == 0:
            h = twice // 2
            if sum(i < (60 - i - j) % h < 41 for j, i in combinations(range(41), 2)) > 209:
                continue
        allowed = {i for i in range(2, 39) for z in range(3, 38)
                   if abs(i - z) >= 3 and 2 * (i + 2 * z - 60) in (0, twice, -twice)}
        check(sum(min(2, sum(abs(6 * i - 120 + off) <= 6 for i in allowed))
                  for off in (-twice, 0, twice)) <= 2)
    print("PASS peak order windows and deletion bounds")


def small(m):
    fees = [(0, 3), (10, 15), (22, 32), (39, 51), (58, 68), (80, 87)]
    levels = {(0, 0, 0, 0): 0}
    for i, row in reversed(list(enumerate(fees, 21))):
        for j, cost in reversed(list(enumerate(row))):
            if not cost:
                continue
            for (q, h, b, c), v in list(levels.items()):
                for l in range(1, 30 - q):
                    z, u, r, w = q + l, h + i * l, b + j * l, c + j * l * (i == 22)
                    if pop.minimum(m, 60 - m, z, u) > 9 * comb(z, 2) - comb(r, 2) + comb(w, 2):
                        break
                    key = z, u, r, w
                    levels[key] = max(levels.get(key, 0), v + cost * l)
    return F(max(levels.values()), 2)


def verify():
    low = 168 + 54 * F(8065, 1951)
    mid = 168 + 54 * F(96497, 21360)
    high = 168 + 54 * F(29645, 5924)
    check(438 < high and 410.5 < mid and 384 < low)
    for m, last, primary, rest in ((38, 29, 264, 189), (39, 28, 294, 150),
                                  (40, 26, 324, 120), (41, 26, 360, 91)):
        P = joint.budgets(60, m)
        check(max(v for _, _, v in P) == primary)
        if m < 40:
            cost = pop.packing(60, m, [0, 9, 24, 45, 66, 90, 126, 150, 186][:last-20])
            check(2 * cost == rest and cost + primary + 9 < low)
        else:
            check(2 * small(m) == rest)
            check(small(m) + (339 if m == 40 else 365) < mid)
        for a in range(last + 1, 70 - m):
            pairs = set()
            for k in range(m + a - 60, 10):
                x, y = m - k, a - k
                for (u, d, p), (w, e, q) in product(P, joint.budgets(60, a)):
                    if 6 * (u + w) + 3 * m * (60 - m) > 3594 + 3 * k * y + k * (k - 1):
                        continue
                    if x + y + k == 60 and 2 * (d + e) + x * y > x * (m - 1) + y * (a - 1) + 54:
                        continue
                    pairs.add((p, q))
            peak = max(p + q for p, q in pairs)
            if m == 41:
                check(peak <= 414 and max(372 + 66, 336 + 24 + 78) < high)
            elif (m, a) == (40, 29):
                check(max(p + q + (40 if p == 324 else 48) for p, q in pairs) < high)
            else:
                check(peak + 18 < low or (87 - m - a <= 20 and peak + 30 < mid))
            print("PASS forward prices", m, a, peak)


if __name__ == "__main__":
    side.main(rim=True, corner=Audit())
    intervals()
    deletions()
    verify()
