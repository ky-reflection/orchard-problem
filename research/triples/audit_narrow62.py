"""Oriented local checks, flex windows and forward class budgets at 62."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt

import audit_pivots62 as alt
import audit_rays65
import narrow62
import polyfan_side_audit as side
from audit_120 import check


class Audit(audit_rays65.Audit):
    filename = "narrow62.csv"
    columns = [(F(272, 5), 8)]


def primary():
    for kind, t, data in alt.domains(37):
        for box, width in alt.outer64.corners(data, 85):
            base = 30 * len(box) - 68 * width + 402
            if base + 120 <= 1005:
                continue
            graph = {a: {b for b in box if sum(abs(i - j) for i, j in zip(a, b)) == 2}
                     for a in box}
            for d in range(1 + (base + 119 - 1005) // 30):
                for drop in combinations(box, d):
                    sub = set(box).difference(drop)
                    if sum(len(set(col)) for col in zip(*sub)) < width:
                        continue
                    degree = {a: len(graph[a] & sub) for a in sub}
                    j = 3 * len(sub) - sum(degree.values()) // 2
                    for extra in (0, 1):
                        bill = 30 * len(sub) - 68 * (j + extra) + 402
                        check(bill + 120 - 136 <= 1005)
                        sites = [p for p in sub if extra or degree[p] == 5]
                        if bill + 20 * min(len(sites), 6) <= 1005:
                            continue
                        if kind == "path":
                            check(len(set().union(*sub)) == 35)
                        else:
                            check(kind == "split" and len({p[0] for p in sub}) == t - 2)
                        pivots = tuple(sorted({z for p in sites for z in data[p]}))
                        check(bill + 20 * alt.marks(37, kind, t, pivots) <= 1005)
    for v in range(30, 85):
        check(30 * v + 402 - 68 * (isqrt(12 * v - 4) + 1) + 120 <= 1005)
    print("PASS alternate pivot windows at 37")


def sums():
    states = {(0, 0, 0): 0}
    for m in range(28, 22, -1):
        for i in (1, 0):
            amount = narrow62.FEES[m][i]
            if not amount:
                continue
            for (q, total, full), cost in list(states.items()):
                for r in range(1, 22 - q):
                    k, h, b = q + r, total + r * m, full + i * r
                    marginal = [v // 37 for v in range(9 * k)] + [v // 25 for v in range(h)]
                    if sum(sorted(marginal)[:h]) + comb(b, 2) > 9 * comb(k, 2):
                        break
                    key = k, h, b
                    states[key] = max(states.get(key, 0), cost + r * amount)
    check(max(states.values()) == 388)
    for a in range(29, 35):
        raw = 0
        for k in range(a - 25, 10):
            limit = 62 * 61 + 58 - 3 * 37 * 25 + k * (3 * a - 2 * k - 1)
            for (u, d, p), (v, e, q) in product(alt.joint.budgets(62, 37), alt.joint.budgets(62, a)):
                if 6 * (u + v) > limit:
                    continue
                if a == 34 and 2 * (d + e) > 28 * 36 + 25 * 33 + 58 - 28 * 25:
                    continue
                raw = max(raw, p + q)
        check(raw == (312, 336, 342, 366, 384, 384)[a - 29])
        if a < 33:
            check(1951 * (2 * raw + 36 + alt.tail(37, a)) < 2 * 752616)
    print("PASS alternate secondary and pair totals")


if __name__ == "__main__":
    side.main(rim=True, corner=Audit())
    primary()
    sums()
