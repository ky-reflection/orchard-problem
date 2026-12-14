"""Folded orders on the 24-circles and the last price at 61. See order61.md."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path

import circle68
import compact60 as base
import eight61
from audit_120 import check
from side_boxes_audit import masks

TABLE = Path(__file__).with_suffix(".csv")
P, R = F(595, 11), F(19, 4)
COL = ((P, R),)
ANTIPODES = {4, 12, 20}


def gaps(row):
    a, b, c = sorted(row)
    return b - a, c - b, 24 + a - c


def cells():
    # Recover actual triples as well as their integer labels.
    labels = {}
    for t in combinations(range(24), 3):
        ds = gaps(t)
        if sum(t) % 24 or min(ds) < 3:
            continue
        label = [None] * 3
        for i, x in enumerate(t):
            delta = ds[i] - ds[i - 1]
            color, rem = divmod(3 * x + delta, 24)
            check(not rem and delta % 3 == 0)
            label[color % 3] = delta // 3
        check(None not in label and tuple(label) not in labels)
        labels[tuple(label)] = frozenset(t)
    return labels


def centers():
    labels = cells()
    target = {t for t in labels.values() if min(gaps(t)) >= 4 and max(gaps(t)) <= 12}
    check(len(target) == 19)
    # Only a flex can be the pivot. The tangent point is its antipode.
    check([x for x in range(0, 24, 2) if (3 * x + 3) % 24 <= 6] == [0, 8, 16])
    possible = {frozenset((x, (x + 10) % 24, (x + 14) % 24)) for x in (0, 8, 16)}
    A, B, C = [list(masks(col)) for col in zip(*labels)]
    found = set()
    for a, X in A:
        for b, Y in B:
            for c, Z in C:
                mask = X & Y & Z
                J = a + b + c
                V = mask.bit_count()
                old = 24 * V - 54 * (J - 9) - 168
                if V < 30 or old + 30 <= 0:
                    continue
                check(old + 30 <= 54)
                box = [pt for i, pt in enumerate(labels) if mask >> i & 1]
                for size in range(V, 29, -1):
                    bill = old - 24 * (V - size)
                    if bill + 30 <= 0:
                        break
                    for sub in combinations(box, size):
                        degree = base.boxes.degrees(set(sub))
                        if sum(i * n for i, n in degree.items()) != 6 * size - 2 * J:
                            continue
                        sites = frozenset(labels[p] for p in sub)
                        marks = len(sites & possible)
                        if bill + 10 * marks <= 0:
                            continue
                        check(target <= sites)
                        check(
                            24 * size - P * (J - 9) - 168 + 2 * R * marks
                            <= 4 * F(603, 88)
                        )
                        found.add(sites)
    check(len(found) == 16 and set.intersection(*map(set, found)) == target)
    print(
        "PASS common retained triples",
        len(found),
        "possible sets",
        len(target),
        "centers",
    )
    return target


def profiles(size, residue):
    pairs = comb(size, 2)
    # B <= size on either side, so retain scores >= pairs-size.
    groups = defaultdict(list)
    for row in circle68.shared(24, residue, size, pairs - size)[1]:
        T = {frozenset(t) for t in combinations(row, 3) if sum(t) % 24 == residue}
        B = {
            frozenset((x, (residue - 2 * x) % 24))
            for x in row
            if (residue - 2 * x) % 24 in row and 3 * x % 24 != residue
        }
        if 3 * len(T) + len(B) < pairs - size:
            continue
        deg = {x: sum(x in t for t in T) for x in row}
        groups[tuple(sorted(deg.values()))].append((T, B, deg))
    return groups


def fold(x, y):
    d = (x + 2 * y) % 48
    return min(d, 48 - d)


def ordered(image):
    for x, y in image.items():
        # Equal directions occur precisely at pairs of partners in a triple.
        pairs = {(fold(x, i), fold(y, j)) for i, j in image.items() if i != x}
        levels = [b for a, b in sorted(pairs)]
        if len(levels) <= 3:
            continue
        rises = sum(a < b for a, b in zip(levels, levels[1:] + levels[:1]))
        if rises not in (1, len(levels) - 1):
            return False
    return True


def matches(left, right):
    A, B, d = left
    C, D, e = right
    order = sorted(d, key=lambda x: list(d.values()).count(d[x]))
    image = {}

    def visit():
        if len(image) == len(order):
            yield image.copy()
            return
        x = order[len(image)]
        for y in e:
            if y in image.values() or e[y] != d[x]:
                continue
            if any(
                frozenset((x, u)) not in B
                and frozenset((y, v)) not in D
                and (-x - u) % 24 not in d
                for u, v in image.items()
            ):
                continue
            if any(
                (frozenset((x, u, v)) in A) != (frozenset((y, image[u], image[v])) in C)
                for u, v in combinations(image, 2)
            ):
                continue
            image[x] = y
            yield from visit()
            del image[x]

    yield from visit()


def overlap(target):
    for size in (8, 7):
        other = profiles(7, 1) if size == 7 else {}
        counts = [0, 0, 0]
        for key, rows in profiles(size, 0).items():
            if size == 7:
                for T, B, d in rows:
                    if ANTIPODES <= d.keys():
                        check(
                            all(
                                3 * len(T) + len(B) + len(D) < 21
                                for _, D, _ in other.get(key, ())
                            )
                        )
            for a, b in combinations_with_replacement(rows, 2):
                if 3 * len(a[0]) + len(a[1]) + len(b[1]) < comb(size, 2):
                    continue
                for image in matches(a, b):
                    counts[0] += 1
                    if not ordered(image):
                        continue
                    counts[1] += 1
                    if any(
                        frozenset(image[x] for x in t) in target for t in a[0] & target
                    ):
                        continue
                    counts[2] += 1
                    check(
                        size == 7
                        and ANTIPODES.isdisjoint(image)
                        and ANTIPODES.isdisjoint(image.values())
                    )
        print("PASS shared", size, counts)
        check(counts == ([132, 48, 0] if size == 8 else [642, 84, 18]))
    # Six full rows would force load 2 or 3 everywhere and every pair
    # would meet in seven. A zero row cannot cover its three antipodes.
    check(6 * 24 == 2 * 61 + 22 and 39 + 3 * 22 == 7 * comb(6, 2))


def price():
    base.side.audit(base.rim.rows, TABLE, COL)
    den, t = base.side.read(TABLE, COL)
    d = den[0]
    check(base.audit.defect(61) == 57)
    need = 3546 - F(57 * t["X"][0] + 216 * t["E"][0], d)
    check(need == F(371607, 10802))
    # Each ordinary piece was at most half a unit. Verify the conversion
    # on all potentially positive triples of size, chain count and marks.
    check(P > 54 and R < 5 and 24 * 57 - 54 * (33 - 9) - 168 + 60 <= 0)
    for v in range(30, 58):
        for j in range(19, 33):
            for s in range(7):
                if 24 * v - 54 * (j - 9) - 168 + 10 * s <= 2:
                    check(24 * v - P * (j - 9) - 168 + 2 * R * s <= 0)
    check(need - 5 * F(603, 88) == F(6063, 43208) > 0)
    print("PASS price at 61", need, "gap", need - 5 * F(603, 88))


def verify():
    eight61.verify()
    overlap(centers())
    price()
    print("PASS order at 61,24")


if __name__ == "__main__":
    verify()
