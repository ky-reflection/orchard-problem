"""Large secondary models against full splits at 41. See intersections61.md."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path

import common61 as c
import companions61
import deletion64
import fortyfour62
import oval41
import pivots62
import slope62
from audit_120 import check
from pair_profile import sites

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = ((F(103, 2), 12),)
# In eighths: primary, secondary, exterior triple ceiling (unscaled).
CAP = {24: (2724, 330, 2), 25: (2690, 364, 7), 26: (2642, 412, 9)}


def local():
    den, table = c.rays65.side.read(TABLE, COLUMNS)
    check(not any(table["+support"]))
    for name, row, base, slope in c.turn61.rows():
        paid = sum(v * table[k][0] for k, v in row.items() if v)
        check(32 * paid >= den[0] * (2 * base + 7 * slope), name)
    return c.population67.demand(61, *(F(table[k][0], den[0]) for k in ("X", "E")))


def price(v, j):
    return 48 * v - 103 * (j - 9) - 336


def nominal(a):
    return 591 - 72 - (a * (61 - a) - 56) // 2


@cache
def budget(N, k, h):
    x = 41 - N
    bills = []
    for e in (0, 1):
        T = len(deletion64.split(N, x, e))
        raw = (
            419
            - k * (21 - k)
            - comb(k, 2)
            - 2 * T
            + 2 * x * (k - h)
            + N * h
            - h * (k - h)
        )
        if not (k == 8 and h < 2 or k == 9 and h == 3):
            bills.append(raw)
            continue
        # Minimize 2*tangent count + occupied oval pairs on the common oval ranks.
        marked = {i for i in range(N) if (e - 2 * i) % N < x}
        edges = [{j for j in range(i) if (e - i - j) % N < x} for i in range(N)]
        best = N
        for ranks in combinations(range(N), k - h):
            Q = set(ranks)
            loss = 2 * len(Q & marked)
            if loss < best:
                best = min(best, loss + sum(len(Q & edges[i]) for i in ranks))
        bills.append(raw - best)
    return max(bills)


def possible(N, m, rows):
    for k in range(m - 20, 10):
        cases = {h: budget(N, k, h) for h in ((3, 5, 7, 9) if k == 9 else range(k + 1))}
        for H in companions61.hits(rows, m, CAP[N][2], k):
            parts = [H.intersection(r) for r in rows]
            pairs = [tuple(r) for r in parts if len(r) == 2]
            triples = [r for r in parts if len(r) == 3]
            charge = 2 * len(rows) - len(pairs) - 2 * len(triples)
            for h, limit in cases.items():
                if charge > limit:
                    continue
                for subset in combinations(H, h):
                    P = set(subset)
                    if any(len(P & r) != 1 for r in triples):
                        continue
                    tangents = [
                        j if i in P else i for i, j in pairs if (i in P) != (j in P)
                    ]
                    if len(tangents) > limit - charge and not (
                        k == 8 and h < 2 or k == 9 and h == 3
                    ):
                        continue
                    if len(tangents) == len(set(tangents)):
                        return True
    return False


def bound(kind, t, m, points, cap, mark_cap=6):
    def marked(B):
        if kind == "rank":
            return pivots62.path(m, t, B)
        if kind == "split":
            return pivots62.split(t, B)
        if kind == "two":
            pivots = {z for i, j, z in B if j - i == 4}
            if not pivots:
                return 0
            return min(len(pivots), fortyfour62.marks(t[0], max(pivots) - min(pivots)))
        return mark_cap

    low = next(
        (
            v
            for v in range(21, len(points) + 1)
            if price(v, c.tiers61.width(v)) + 48 * mark_cap > cap
        ),
        len(points) + 1,
    )
    for box, j in c.outer64.corners(points, low):
        count = min(mark_cap, marked(box))
        if price(len(box), j) + 48 * count <= cap:
            continue
        for size in range(len(box), low - 1, -1):
            if price(size, j) + 48 * count <= cap:
                break
            for omit in combinations(box, len(box) - size):
                sub = box.difference(omit)
                if sum(len(set(col)) for col in zip(*sub)) != j:
                    continue
                deg = {
                    z: sum(
                        (z[0] + i, z[1] + delta, z[2] + h) in sub
                        for i, delta, h in c.c.boxes.MOVES
                    )
                    for z in sub
                }
                J = 3 * size - sum(deg.values()) // 2
                five = [z for z in sub if deg[z] == 5]
                if price(size, J) + 48 * min(count, len(five), marked(five)) > cap:
                    return False
    return True


def models(m):
    for k, t, pts in c.c.boxes.domains(m, pairs=False):
        if k == "rank" and 2 * t <= 3 * m - 3:
            yield k, t, pts, deletion64.ranks(m, t)
        elif k == "split":
            x, n, e = t
            yield k, t, pts, deletion64.split(n, x, e)
        elif k in ("repeat", "separate"):
            check(bound(k, t, m, pts, 330, 6 if k == "repeat" else 0))
    for x in range(8, m - 3):
        for t in range((m + x - 3) // 2 + 1):
            pts = sites(x, m - x, 1, t)
            rows = [
                (i, j, x + t - i - j)
                for i, j in combinations(range(x), 2)
                if 0 <= t - i - j < m - x
            ]
            yield "two", (x, t), pts, rows


def secondary():
    for m in range(27, 30):
        check(nominal(m) == {27: 88, 28: 85, 29: 83}[m])
        for k, t, pts, rows in models(m):
            if len(rows) > nominal(m) or len(pts) < 30:
                continue
            for N, (_, cap, _) in CAP.items():
                if possible(N, m, rows):
                    check(bound(k, t, m, pts, cap), m, k, t, N)
                    break
        for a in range(2, (m - 6) // 3 + 1):
            for b in range(a, (m - 6 - a) // 2 + 1):
                size = m - 6 - a - b
                for t in range((m - 9) // 2 + 1):
                    pts = [
                        (i, j, t - i - j)
                        for i in range(a)
                        for j in range(b)
                        if 0 <= t - i - j < size
                    ]
                    if bound("three", t, m, pts, 330, 0):
                        continue
                    check((a, b, size, t) == (7, 8, 8, 10))
                    rows = [
                        (i, 9 + j, 19 + 13 - i - j)
                        for i in range(9)
                        for j in range(10)
                        if 0 <= 13 - i - j < 10
                    ]
                    check(
                        not possible(24, 29, rows) and bound("three", t, m, pts, 364, 0)
                    )
        print("PASS secondary windows", m, flush=True)
    check(all(price(v, c.tiers61.width(v)) + 288 <= 330 for v in range(21, 30)))


def primary():
    for k, t, pts in c.c.boxes.domains(41, pairs=False):
        if k != "split" or t[1] not in CAP:
            continue
        limit = CAP[t[1]][0]
        check(bound(k, t, 41, pts, limit, 2), t)
        for vs in c.cross61.sums(len(pts), 21):
            check(sum(price(v, c.tiers61.width(v)) for v in vs) + 288 <= limit, t, vs)
    print("PASS primary at 103/2")


def several():
    check(all(oval41.LIMITS[N] >= 72 for N in CAP))
    check(c.c.boxes.expansion(59) > 88)
    check(c.c.boxes.expansion(21) >= 40)
    degree = {}
    for v in range(22, 37):
        j = c.tiers61.width(v)
        degree[v] = 0
        for x in range(2, j // 3 + 1):
            for y in range(x, (j - x) // 2 + 1):
                for t in range(j):
                    B = [
                        (i, h, t - i - h)
                        for i in range(x)
                        for h in range(y)
                        if 0 <= t - i - h < j - x - y
                    ]
                    for pts in combinations(B, v):
                        d = c.c.boxes.degrees(set(pts))
                        if sum(i * r for i, r in d.items()) == 6 * v - 2 * j:
                            degree[v] = max(degree[v], d[5])
    for vs in c.cross61.sums(58, 21):
        base = sum(price(v, c.tiers61.width(v)) for v in vs)
        check(base + 288 - 103 <= 330)
        check(base + 48 * min(6, sum(degree.get(v, 6) for v in vs)) <= 330)
    check(comb(14, 2) > nominal(28))
    check(max(max(row) for m, row in slope62.SMALL.items() if m <= 22) <= 660)
    check(max(light for light, _ in slope62.SMALL.values()) <= 660)
    print("PASS several pieces at 103/2")


def verify():
    demand = local()
    several()
    primary()
    secondary()
    gap = demand - max(F(a + b, 8) for a, b, _ in CAP.values())
    check(gap > 0)
    print("PASS full splits against larger secondaries", gap)


if __name__ == "__main__":
    verify()
