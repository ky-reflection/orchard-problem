"""Two large curves at (68,46). All bills here use P=48 and lambda=2."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import isqrt
from pathlib import Path

import audit72 as audit
import exclusive68 as ex
import marks66
import middle60
import polyfan_flex_boxes as boxes
import polyfan_rim as rim
import polyfan_side as side
from audit_120 import check
from side_boxes_audit import masks

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = ((48, 4),)


@cache
def price():
    side.audit(rim.rows, TABLE, COLUMNS)
    den, table = side.read(TABLE, COLUMNS)
    d = den[0]

    # No third curve has size above 19. Check even boxes with D=-6.
    for m in range(12, 20):
        for kind, z, cells in boxes.domains(m):
            if kind == "pair":
                check(z * (z - 5) // 2 < 19)
            elif len(cells) >= 19:
                check(no_small_charge(cells))
    check(all(6 * v - 12 * (isqrt(12 * v - 4) + 1) + 66 <= -6 for v in range(8, 19)))

    return d, table["X"][0], table["E"][0]


def demand(n):
    d, x, e = price()
    f = audit.defect(n)
    return Fraction((n * (n - 1) - 2 * f) * d - f * x - 4 * (f - 3) * e, d)


def no_small_charge(cells):
    A, B, C = [list(masks(col)) for col in zip(*cells)]
    for a, X in A:
        for b, Y in B:
            if (X & Y).bit_count() < 19:
                continue
            for c, Z in C:
                v = (X & Y & Z).bit_count()
                if v >= 19 and v >= 2 * (a + b + c) - 12:
                    return False
    return True


def possible(T, cap):
    # Moving a point to the shared set changes weights 6 -> 2 -> 0.
    # The current decrease for each point bounds every later decrease.
    def visit(triples, pairs, cand, k):
        price = 6 * len(triples) + 2 * len(pairs)
        if price <= cap:
            return True
        if not k:
            return False
        gain = Counter()
        for r in triples:
            for x in r:
                gain[x] += 4
        for r in pairs:
            for x in r:
                gain[x] += 2
        order = sorted(cand, key=lambda x: -gain[x])
        for j, x in enumerate(order):
            if price - sum(gain[y] for y in order[j : j + k]) > cap:
                return False
            q = [pair for pair in pairs if x not in pair]
            t = []
            for row in triples:
                if x in row:
                    q.append(tuple(y for y in row if y != x))
                else:
                    t.append(row)
            if visit(t, q, order[j + 1 :], k - 1):
                return True
        return False

    return visit(T, [], range(31), 9)


def exterior():
    x, y, z = 37, 22, 9
    cap = x * 45 + y * (y - 1) + audit.defect(68) - x * y - 2 * 567 - (z + 1) // 2
    check(cap == 238)
    # Eliminate all full path and split models above 84 when d >= 567.
    limits = {(30, 0): 108, (31, 0): 126}
    seen = set()
    for kind, label, M, t, g in ex.models(31, 84):
        if (kind, label) in seen:
            continue
        seen.add((kind, label))
        if kind == "rank":
            rows = [v for v in combinations(range(31), 3) if sum(v) == label]
            check(len(rows) == t and not possible(rows, cap))
        else:
            N, length = label
            limits[N, length] = M
            for h in range(2):
                rows = [
                    (a, b, N + i)
                    for a, b in combinations(range(N), 2)
                    if (i := (h - a - b) % N) < length
                ]
                check(not possible(rows, cap))
    check(len(seen) == 12)
    ex.dense.verify(
        68,
        31,
        300,
        80,
        84,
        31,
        middle60.chords,
        omit_sums=tuple(range(93)),
        split_prices=limits,
        aab_limits=(((20, 11, 24), 90),),
    )
    print("PASS exterior cut", cap, len(seen), "supports")


def aab():
    # The exceptional AAB box. A smaller second segment can be padded.
    cells = [
        (i, j, 24 - i - j)
        for i, j in combinations(range(1, 19), 2)
        if j - i >= 3 and 1 <= 24 - i - j <= 9
    ]
    check(len(cells) == 60)
    count = 0
    A, B, C = [list(masks(col)) for col in zip(*cells)]
    for a, X in A:
        for b, Y in B:
            for c, Z in C:
                mask = X & Y & Z
                v = mask.bit_count()
                j = a + b + c
                if v < 2 * j + 4:
                    continue
                check((v, j) == (58, 27))
                box = frozenset(row for i, row in enumerate(cells) if mask >> i & 1)
                deg = boxes.degrees(box)
                check(
                    sum(k * w for k, w in deg.items()) == 6 * v - 2 * j and deg[5] == 2
                )
                count += 1
    check(count == 1)
    check(58 + 19 > audit.labels.capacities(31, 28)[-1])
    check(58 + 27 + 3 + boxes.expansion(19) > 124)


def primary():
    # At most 492 with nominal budget 230. Retain both lengths 45,46.
    limits = {}
    for s in (45, 46):
        for kind, label, M, t, g in ex.models(s, 492):
            check(t > 230)
            if kind == "split":
                limits[label] = M
    ex.dense.verify(
        68,
        46,
        300,
        195,
        492,
        45,
        middle60.chords,
        omit_sums=tuple(range(138)),
        split_prices=limits,
    )
    check(ex.cap(46, 35, 195, 492, 230) <= 492)
    check(ex.cap(46, 35, 195, 504, 240) <= 504)
    for M in (516, 522, 528, 534, 540):
        check(ex.cap(46, 35, 195, M, 264) <= M)
    check(max(M for M, t, g in ex.exceptions(68, 46) if t <= 240 and M <= 516) <= 504)
    # Reuse the full-support flex argument, also for sums 63 and 72.
    marks66.peak_marks()
    models = list(ex.models(46, 516))
    check(min(t for _, _, _, t, _ in models) >= 238)
    check(
        {(M, t, g) for M, t, g in ex.exceptions(68, 46) if M > 516}
        == {(M, t, g) for _, _, M, t, g in models}
    )
    check(
        {(kind, z) for kind, z, M, t, g in models if g < 567}
        == {("split", (29, 17)), ("rank", 63), ("rank", 72)}
    )
    check(3 * (18 - 3) < 2 * 28)
    for t in (63, 72):
        for z in range(2, 44):
            if abs(3 * z - t) <= 3:
                for e in range(3, 43):
                    if abs(z - e) >= 3:
                        check(0 < abs(z + 2 * e - t) < 46)
    return models


def final_pair():
    check(audit.path.pure(31) // 6 == 145 and not any(audit.path.full(68, 31)))
    check(audit.K(68, 46) + 3 * 9 * 22 + 72 == 6 * 375)
    check(ex.side_boxes.bound(31)[0] == 16 * 126)
    check(ex.LIMITS[68, 46] == (504, 195))
    check(ex.LIMITS[68, 31] == (102, 80))
    options = ex.exceptions(68, 31)
    for U, h, M, total in ((144, 30, 108, 114), (134, 29, 102, 102)):
        check(max(p for p, t, g in options if t <= U) <= M)
        check(ex.cap(31, h, 80, M, U) <= total)
    exterior()
    aab()
    for U, h, M, total in ((134, 29, 90, 96), (128, 29, 90, 90), (124, 28, 84, 84)):
        check(ex.cap(31, h, 80, M, U) <= total)
        check((h + 1) * (h - 2) > 6 * U)
    models = primary()
    best = 0
    # The primary envelope below 522 needs no exceptional support.
    # Otherwise use a piece of largest price cap. The cap can exceed
    # its realized price, but its forced triples and mark limit remain.
    for v in range(146):
        U = 375 - v
        for kind, z, M, t, g in [("ordinary", None, 516, 0, 0), *models]:
            if U < t:
                continue
            p = M
            if kind == "ordinary" and U <= 240:
                p = 492 if U <= 230 else 504
            q = 126 if v == 145 else 114 if v >= 135 else 102
            pm = (
                4
                if M == 540
                or (M >= 522 and g < 567)
                or (kind == "split" and z == (28, 18))
                else 6
            )
            qm = 6
            if g >= 567 and v < 135:
                q = 90 if v <= 128 else 96
                if v <= 124:
                    # Without the exceptional box the bill is at most 84+12.
                    check(84 + 12 == 90 + 2 * 3)
                    qm = 3
            best = max(best, p + q + 2 * min(pm + qm, 2 * (U - t)))
    check(best <= 644, best)
    print("PASS double marks at 68,46,31", best)


def verify():
    check(19 * demand(68) == 12267 and demand(68) > 644)
    check(ex.bound(68, 46, 30) == 624)
    check(ex.LIMITS[68, 30] == (84, 76))
    check(audit.K(68, 46) + 3 * 9 * 21 + 72 == 2223)
    check(2223 // 6 - 135 <= 237)
    check(max(M for M, t, g in ex.exceptions(68, 30) if t < 135) <= 84)
    check(ex.cap(30, 29, 76, 84, 134) <= 84)
    check(ex.side_boxes.bound(30)[0] == 108 * 16)
    check(audit.path.full(68, 30)[audit.labels.PRICES.index(48)] <= 84 * 16)
    check(max(504 + 108 + 24, 534 + 84 + 24, 540 + 84 + 20) == 644)
    final_pair()


if __name__ == "__main__":
    verify()
