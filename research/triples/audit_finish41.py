"""Alternative pivot, deletion and forward partition checks at 41 of 61."""

from itertools import combinations
from math import isqrt

import audit_pivots62 as alt
import chords61
from audit_120 import check


def chains(v):
    grid = max(18, isqrt(12 * v - 4) + 1)
    if v < 100:
        return grid
    return max(grid, 34 + sum(v >= z for z in (100, 103, 108, 112, 115)))


def partitions():
    for p, s, unit in ((51, 17, 4), (103, 48, 8)):
        best = {(0, 0): 0}
        for v in range(153):
            for count in range(4):
                if (v, count) not in best:
                    continue
                cost = best[v, count] + 6 * s
                if count == 3 or count == 2 and v <= 139:
                    cap = 2260 if count == 3 or v <= 128 else 2396 if v <= 136 else 2472
                    check(cost <= (1304 if unit == 4 else cap))
                for x in range(21, 153 - v):
                    k = v + x, min(3, count + 1)
                    fee = unit * (6 * x - 42) - p * (chains(x) - 9)
                    best[k] = max(best.get(k, -10000), best[v, count] + fee)
    print("PASS forward partitions at 41")


def boxes(m, last=54):
    for kind, z, data in alt.domains(m):
        if kind == "path" and (m != 41 or z <= last):
            yield kind, z, data
        elif kind == "split" and m < 41 or kind == "repeat":
            yield kind, z, data
    for x in range(8, m - 3):
        y = m - x
        for t in range((m + x - 3) // 2 + 1):
            if min((x - 4) * (x - 5) // 2, (y - 2) * (x - 4) // 2) < 100:
                continue
            data = {}
            for k in range(1, y - 1):
                for j in range(1, x - 1):
                    i = t - j - k
                    if 1 <= i <= j - 3:
                        data[i, j, k] = [k] if i + 4 == j else []
            yield "two", (x, t), data


def marks(m, kind, t, data, sub):
    pivots = sorted(set(z for p in sub for z in data[p]))
    if kind == "repeat":
        return 6
    if not pivots:
        return 0
    if kind == "two":
        x = t[0]
        d = 3 * (pivots[-1] - pivots[0])
        return min(len(pivots), 6 if d + 6 >= 2 * x - 2 else 2 + (d > x - 1) + (d > x + 5))
    if kind == "split" and m == 40 and t in (16, 17):
        return min(2, len(pivots))
    return min(len(pivots), alt.marks(m, kind, t, tuple(pivots)))


def within(m, kind, t, data, cap):
    for pts, j in alt.outer64.corners(data, 107):
        allowance = 6 * len(pts) - 42 + 36
        if 8 * allowance - 103 * (j - 9) <= cap:
            continue
        bound = marks(m, kind, t, data, pts)
        excess = 48 * (len(pts) + bound - 7) - 103 * (j - 9) - cap
        if excess <= 0:
            continue
        near = {u: {v for v in pts if sum(abs(i - k) for i, k in zip(u, v)) == 2} for u in pts}
        for r in range((excess + 47) // 48):
            for lost in combinations(pts, r):
                sub = pts.difference(lost)
                if sum(len(set(col)) for col in zip(*sub)) < j:
                    continue
                missing = {p: 6 - len(near[p] & sub) for p in sub}
                five = [p for p in sub if missing[p] == 1]
                bonus = min(len(five), marks(m, kind, t, data, five))
                if 48 * (len(sub) + bonus - 7) - 103 * (sum(missing.values()) // 2 - 9) > cap:
                    return False
    return True


def deleted(m, kind, t, target, *, limit=9):
    if kind == "path":
        chords61.survive(m, [r for r in combinations(range(m), 3) if sum(r) == t], target, limit)
    elif kind == "two":
        x, total = t
        rows = [(i, j, h + x) for h in range(m - x) for j in range(x)
                if 0 <= (i := total - j - h) < j]
        chords61.survive(m, rows, target, limit)
    else:
        check(kind == "split")
        N = m - t
        for shift in range(2):
            rows = [(i, j, N + h) for h in range(t) for j in range(N)
                    if (i := (shift - j - h) % N) < j]
            chords61.survive(m, rows, target, limit)


def verify():
    partitions()
    for m in range(36, 42):
        for kind, t, data in boxes(m):
            for pts, j in alt.outer64.corners(data, 100):
                check(j >= chains(min(len(pts), 118)))
            if len(data) < 107:
                continue
            for limit, size, target in ((2260, 128, 0), (2396, 136, 34), (2472, 139, 55)):
                if len(data) <= size and within(m, kind, t, data, limit):
                    if target:
                        deleted(m, kind, t, target)
                    break
            else:
                check(False, m, kind, t)
        print("PASS pivot and deletion replay", m)


if __name__ == "__main__":
    verify()
