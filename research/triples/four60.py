"""Four units per mark at P=48. See opening60.md."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import isqrt
from pathlib import Path

import audit72
import outer64
import pivots62
import polyfan_flex_boxes as boxes
import polyfan_side as side
import population67
import rays65
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")


@cache
def demand():
    den, table = side.read(TABLE, ((48, 8),))
    check(tuple(table["+flex"]) == (4 * den[0],))
    check(not any(table["+support"]))
    count = 0
    for name, row, base, slope in rays65.rows():
        paid = sum(a * table[k][0] for k, a in row.items() if a)
        check(16 * paid >= base * den[0], name)
        count += 1
    check(count == 27179)
    total = population67.demand(60, F(table["X"][0], den[0]), F(table["E"][0], den[0]))
    check(total == F(1298031, 2962))
    print("PASS price four", count, "inequalities, demand", total)
    return total


def raw(v, j):
    return 6 * v - 12 * j + 66


def subsets(cells, J, lo, hi, target):
    # All projection levels must occur. Test the induced graph, since
    # deleting a unit edge costs twelve and creates at most two marks.
    for v in range(min(len(cells), hi), lo - 1, -1):
        if raw(v, J) + 24 <= target:
            break
        for sub in combinations(cells, v):
            if sum(len(set(col)) for col in zip(*sub)) != J:
                continue
            sites = set(sub)
            degrees = {
                (x, y, z): sum((x + a, y + b, z + c) in sites for a, b, c in boxes.MOVES)
                for x, y, z in sites
            }
            j = 3 * v - sum(degrees.values()) // 2
            check(j >= J)
            five = [p for p, d in degrees.items() if d == 5]
            if raw(v, j) + 4 * min(len(five), 6) > target:
                yield sub, j, five


def small():
    for J in range(10, 18):
        for a in range(2, J // 3 + 1):
            for b in range(a, (J - a) // 2 + 1):
                for t in range(J):
                    box = [(i, h, t - i - h) for i in range(a) for h in range(b)
                           if 0 <= t - i - h < J - a - b]
                    check(not any(subsets(box, J, 8, 20, 0)))
    check(raw(20, 18) + 24 <= 0)
    for m in range(12, 21):
        for kind, _, cells in boxes.domains(m):
            if kind == "pair":
                continue
            for box, J in outer64.corners(cells, 21):
                check(not any(subsets(box, J, 21, len(box), 0)))
    for N in range(8, 11):
        V = N * (N - 5) // 2
        last = (V + 14) // 2
        check(last < 4 * N and raw(V, last + 1) + 24 <= 0)
        cells = [(q, q + d, -2 * q - d) for q in range((last - 1) // 2)
                 for d in range(3, N - 2)]
        for box, J in outer64.corners(cells, 21):
            check(raw(min(V, len(box)), J) + 24 <= 0)
    print("PASS no positive piece below 21 sites or 21 originals")


def proper():
    # No closed circle of order 27 or 28. The full mixed pair is
    # bounded by its ordinary price plus the six marks.
    col = audit72.labels.PRICES.index(48)
    check(audit72.path.full(60, 28)[col] <= 16 * 42)
    tests = 0
    for m in (27, 28):
        check(min(audit72.K(62, m), audit72.path.pure(m)) == audit72.path.pure(m))
        check(3 * boxes.expansion(21) > audit72.path.pure(m) // 6)
        cap = audit72.labels.capacities(m, 26)
        check(cap[-1] <= 60)
        def grid(v):
            return raw(v, next(i for i, a in enumerate(cap, 6) if a >= v))
        for u in range(21, 40):
            for v in range(21, 61 - u):
                check(grid(u) + grid(v) <= 42)
        for kind, key, cells in boxes.domains(m):
            if kind == "pair" or (kind == "circle" and key[0] > 26):
                continue
            check(len(cells) <= 60)
            for box, J in outer64.corners(cells, 43):
                for sub, j, five in subsets(box, J, 43, 60, 66):
                    if kind == "rank":
                        check({i for p in sub for i in p} == set(range(1, m - 1)))
                        marks = pivots62.path(m, key, five)
                    else:
                        check(kind == "split" and {p[0] for p in sub} == set(range(1, key[0] - 1)))
                        marks = pivots62.split(key, five)
                    check(raw(len(sub), j) + 4 * marks <= 66)
                    tests += 1
    check(max(raw(v, isqrt(12 * v - 4) + 1) for v in range(21, 43)) == 42)
    print("PASS proper supports 27 and 28 at price four", tests)


if __name__ == "__main__":
    demand()
    small()
    proper()
