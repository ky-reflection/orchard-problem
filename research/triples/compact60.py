"""Small supporting cubics at high boundary prices. See compact60.md."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, isqrt
from pathlib import Path

import audit72 as audit
import circle68
import polyfan_flex_boxes as boxes
import polyfan_rim as rim
import polyfan_side as side
from audit_120 import check
from side_boxes_audit import masks

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = ((54, 5), (56, 5), (54, 3), (58, 3))
# Quarter units, by support size from 24 up. Ordinary and full circle.
BOUNDS = {
    60: ((6, 30), (44, 60)),
    62: ((0, 18),),
    64: ((0, 6), (20, 28), (40, 68)),
    65: ((0, 0), (0, 0), (6, 22)),
}
PRICE = {60: 0, 61: 0, 62: 2, 64: 1, 65: 3}
LIMITS = {n: 23 + len(caps) for n, caps in BOUNDS.items()}


def small():
    # A missing lattice edge can create at most two new degree-five sites.
    # Use even lambda=3 here. This covers every column in this file.
    for v in range(8, 30):
        for j in range(isqrt(12 * v - 4) + 1, 21):
            base = 24 * v - 54 * (j - 9) - 168
            if base + 72 <= 0:
                break
            for x in range(2, j // 3 + 1):
                for y in range(x, (j - x) // 2 + 1):
                    for t in range(j):
                        box = [
                            (a, b, t - a - b)
                            for a in range(x)
                            for b in range(y)
                            if 0 <= t - a - b < j - x - y
                        ]
                        for sub in combinations(box, v):
                            d = boxes.degrees(set(sub))
                            extra = sum(i * w for i, w in d.items()) - 6 * v + 2 * j
                            if extra >= 0:
                                check(base + 12 * min(6, d[5] + extra) <= 0, v, j)
    check(24 * 29 - 54 * (21 - 9) - 168 + 72 <= 0)
    check(2 * boxes.expansion(30) > audit.path.pure(26) // 6)
    for m in range(12, 27):
        check(audit.labels.capacities(m, m)[-1] < 60)


def check_box(box, j, p, r, cap):
    v = len(box)
    base = 24 * v - p * (j - 9) - 168
    if base + 12 * r <= cap:
        return
    # One extra chain or at least two omissions.
    check(
        base + 12 * r - p <= cap and (v < 32 or base + 12 * r - 48 <= cap),
        v,
        j,
        p,
        r,
        cap,
    )
    for size in (v, v - 1):
        if size < 30 or base - 24 * (v - size) + 12 * r <= cap:
            continue
        for sub in combinations(box, size):
            deg = boxes.degrees(set(sub))
            if sum(k * t for k, t in deg.items()) == 6 * size - 2 * j:
                check(
                    base - 24 * (v - size) + 2 * r * min(6, deg[5]) <= cap,
                    v,
                    j,
                    p,
                    r,
                    cap,
                    deg,
                )


def curves(m):
    for kind, z, cells in boxes.domains(m):
        if len(cells) < 30:
            continue
        full = kind == "circle" and z[0] == m
        tests = []
        for n, limit in LIMITS.items():
            if m <= limit:
                cap = BOUNDS[n][m - 24][full] if m >= 24 else 0
                tests.append((*COLUMNS[PRICE[n]], cap))
        A, B, C = sorted(
            (
                [item for item in masks(col) if item[1].bit_count() >= 30]
                for col in zip(*cells)
            ),
            key=len,
        )
        for a, X in A:
            for b, Y in B:
                if (X & Y).bit_count() < 30:
                    continue
                for c, Z in C:
                    mask = X & Y & Z
                    j = a + b + c
                    v = mask.bit_count()
                    if kind == "pair":
                        v = min(v, z * (z - 5) // 2)
                    if v < 30 or 24 * v - 54 * (j - 9) - 168 + 60 <= 0:
                        continue
                    check(kind != "pair", m, z, v, j)
                    box = [pt for i, pt in enumerate(cells) if mask >> i & 1]
                    if m == 25:
                        unmarked = 24 * v - 54 * (j - 9) - 168
                        check(unmarked <= 24)
                        if full and unmarked > 12:
                            # Otherwise four possible marks already give <=52.
                            check_box(box, j, 54, 5, 52)
                    for p, r, cap in tests:
                        check_box(box, j, p, r, cap)


@cache
def local():
    side.audit(rim.rows, TABLE, COLUMNS)
    small()
    for m in range(12, 27):
        curves(m)
    print("PASS high boundary prices through 26")
    return side.read(TABLE, COLUMNS)


def demand(n, i=None):
    den, t = local()
    if i is None:
        i = PRICE[n]
    f = audit.defect(n)
    d = den[i]
    return n * (n - 1) - 2 * f - Fraction(t["X"][i] * f + 4 * t["E"][i] * (f - 3), d)


def packing(n, refined):
    # All rows with positive allowance contain disjoint sets of >=30 G sites.
    top = n * (n - 1) // 180
    types = [
        (m, b, v)
        for m, caps in enumerate(BOUNDS[n], 24)
        for b, v in enumerate(caps)
        if v and (refined or b)
    ]
    reject = set()

    def visit(q, H, b, fee, seq, limit):
        need = sum(i // n for i in range(H))
        cap = 9 * comb(q, 2) - comb(b, 2)
        if need > cap:
            return 0
        if refined and fee >= 4 * demand(n):
            # Equality makes all loads balanced. Count meetings on one full 25.
            check(n == 60 and (q, H, b, fee) == (12, 297, 4, 502) and need == cap)
            check((25, 1) in seq)
            k, high = divmod(H, n)
            check(25 * (k - 1) + max(0, 25 - (n - high)) > 9 * (q - 1) - (b - 1))
            reject.add(seq)
            return 0
        best = fee
        if q < top:
            for i in range(limit):
                s, flag, price = types[i]
                best = max(
                    best,
                    visit(
                        q + 1,
                        H + s,
                        b + flag * refined,
                        fee + price,
                        seq + ((s, flag),),
                        i + 1,
                    ),
                )
        return best

    best = visit(0, 0, 0, 0, (), len(types))
    check(len(reject) == int(refined and n == 60))
    return best


def high_line(n, i=None, saving=80):
    den, t = local()
    if i is None:
        i = PRICE[n]
    p, _ = COLUMNS[i]
    # High-line payment at this column, with the same conservative size 89.
    d = den[i]
    x, e, a = (t[k][i] for k in ("X", "E", "A"))
    for r in range(4, 14):
        size = r * (89 - r) // 2
        pay = (x + 4 * e) * comb(r, 2) + 4 * e * (r - 3) - 2 * r * a - saving * d
        for v in range(8, size + 1):
            j = min(h + (2 * v + h - 1) // h for h in range(2, r - 1))
            check(4 * v * pay > size * d * max(0, 24 * v - p * (j - 9) - 168))


def verify(n, m):
    check(m == LIMITS[n])
    high_line(n)
    gross = packing(n, False)
    check(gross < 4 * (demand(n) + 80), n, gross, demand(n))
    circle68.circles()
    best = packing(n, True)
    check(best < 4 * demand(n))
    print("PASS compact", n, m, gross / 4, best / 4, demand(n), flush=True)


if __name__ == "__main__":
    for n, m in LIMITS.items():
        verify(n, m)
