"""Forward packing, corner peeling and an independent deletion recurrence."""

from itertools import combinations, product
from math import comb, isqrt

import audit_centres62
import audit_middle64
import audit_pivots62 as alt
import cross61
from audit_120 import check


def packed(m, last, plain):
    states = {(0, 0, 0, 0): 0}
    for a in range(last, 23, -1):
        low = {31: 171, 33: 228}.get(a, audit_centres62.LIGHT[a - 24])
        high = 0 if plain or a >= 32 or m == 35 and a == 31 else audit_centres62.HEAVY[a - 24]
        for price, full in ((high, True), (low, False)):
            if not price:
                continue
            for (q, h, b, g), old in list(states.items()):
                for i in range(1, 21 - q):
                    k, n = q + i, h + i * a
                    l = b + i * full * (a != 30)
                    v = g + i * full * (a >= 30)
                    slots = [x // m for x in range(9 * k)] + [x // (61 - m) for x in range(n)]
                    if v > 1 or sum(sorted(slots)[:n]) + comb(l, 2) > 9 * comb(k, 2):
                        break
                    key = k, n, l, v
                    states[key] = max(states.get(key, 0), old + i * price)
    return max(states.values())


def four():
    for m, cap in ((34, 186), (35, 199)):
        for kind, key, data in alt.domains(m):
            for box, width in alt.outer64.corners(data, 70):
                raw = 6 * len(box) - 12 * width + 66
                if raw + 24 <= cap:
                    continue
                graph = {p: {q for q in box if sum(abs(i - j) for i, j in zip(p, q)) == 2}
                         for p in box}
                for k in range((raw + 23 - cap) // 6 + 1):
                    for dropped in combinations(box, k):
                        keep = box.difference(dropped)
                        if sum(len(set(c)) for c in zip(*keep)) < width:
                            continue
                        degree = {p: len(graph[p] & keep) for p in keep}
                        cost = 66 + 6 * (sum(degree.values()) - 5 * len(keep))
                        for loss in (0, 1):
                            sites = [p for p in keep if loss or degree[p] == 5]
                            if cost - 12 * loss + 4 * min(6, len(sites)) <= cap:
                                continue
                            pivots = tuple(sorted({i for p in sites for i in data[p]}))
                            check(cost - 12 * loss + 4 * alt.marks(m, kind, key, pivots) <= cap)
        check(max(6 * v - 12 * (isqrt(12 * v - 4) + 1) + 90 for v in range(21, 70)) <= cap)
    print("PASS alternate four-unit pivots")


def replay():
    for m in (33, 34, 35):
        for cells, triples in cross61.deletion_models(m):
            if len(cells) < 60:
                continue
            price = max((12 * len(box) - 27 * j + 195
                         for box, j in alt.outer64.corners(cells, 60)), default=0)
            if price >= 238:
                audit_middle64.minimum(m, triples, 10 if price >= 276 else 1)
    print("PASS exterior counts by degree recurrence")
    for m, a, simple, expected in ((33, 33, False, 240), (32, 33, True, 234),
                                    (34, 32, False, 210), (35, 31, False, 171)):
        check(packed(m, a, simple) == expected)
    for m, a, cap in ((34, 33, 312), (35, 32, 312), (35, 33, 330), (35, 35, 348)):
        x = alt.joint.budgets(61, m)
        y = alt.joint.budgets(61, a)
        upper = 61 * 60 + 57 - 3 * m * (61 - m) + 27 * (a - 9) + 72
        if a == 35:
            check(min(d for _, d, cost in x if cost > 162) >= 288)
        check(max(p + q for (u, d, p), (v, e, q) in product(x, y)
                  if 6 * (u + v) <= upper and (a != 35 or d + e <= 574)) == cap)
    print("PASS alternate joint budgets and packing")


if __name__ == "__main__":
    four()
    replay()
