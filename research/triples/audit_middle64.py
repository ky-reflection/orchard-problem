"""Deletion, small boxes and profile checks in the other direction at 64."""

from fractions import Fraction as F
from itertools import combinations
from math import comb

import audit_arc65
import audit_chains64
import audit_exclusive68
import audit_outer64
import audit_population67
import audit_sums65
import fan_labels as labels
from audit_120 import check
from side_boxes_audit import masks


def minimum(n, rows, floor=75):
    # No correction for edges between deletions. Keep a vertex or
    # drop it and recompute degrees on the remaining triples.
    incidences = [set() for _ in range(n)]
    for row in rows:
        for i in row:
            incidences[i].add(row)

    def visit(live, choices, left):
        check(len(live) >= floor)
        if not left or not choices:
            return
        weighted = sorted((len(live & incidences[i]), i) for i in choices)
        if sum(d for d, _ in weighted[-left:]) <= len(live) - floor:
            return
        selected = weighted[-1][1]
        rest = choices - {selected}
        visit(live - incidences[selected], rest, left - 1)
        visit(live, rest, left)

    visit(set(rows), set(range(n)), 9)


def replay():
    for n, start, end in ((44, 60, 64), (45, 59, 60)):
        for s in range(start, end + 1):
            minimum(n, [(a, b, s - a - b) for a, b in combinations(range(n), 2) if b < s - a - b < n])
    for size in range(23, 29):
        for r in range(2):
            minimum(44, [
                (i, j, k + size)
                for k in range(44 - size) for i in range(size)
                for j in [(r - k - i) % size] if i < j
            ])
    for n in (27, 28):
        for t in range(n):
            tangent = sum((t - 2 * i) % n != i for i in range(n))
            inside = (comb(n, 2) - tangent) // 3
            check(652 - inside - (n * (64 - n) - 60 + 1) // 2 < 75)
    print("PASS nine deletions by direct residual degrees")


def expensive(rows):
    masks3 = [
        [(d, w) for d, w in masks(axis) if w.bit_count() >= 44] for axis in zip(*rows)
    ]
    if not masks3:
        return
    A, B, C = masks3
    for a, x in A:
        for b, y in B:
            if (x & y).bit_count() < 44:
                continue
            for c, z in C:
                mask = x & y & z
                if mask.bit_count() < 44:
                    continue
                amount = 6 * mask.bit_count() - 12 * (a + b + c) + 66
                if amount <= 48:
                    continue
                check(amount == 54)
                points = [p for h, p in enumerate(rows) if mask >> h & 1]
                deg = {
                    p: sum(sum(abs(x - y) for x, y in zip(p, q)) == 2 for q in points)
                    for p in points
                }
                if 6 * len(points) - sum(deg.values()) == 2 * (a + b + c):
                    yield [p for p in points if deg[p] == 5]


def secondary():
    audit_outer64.secondary(27, 52)
    count = 0
    for t in range(12, 70):
        rows = [(i, j, k) for _, i, j, k in labels.rank(28, t)]
        for shape in expensive(rows):
            pivots = {t - i - j for p in shape for i, j in combinations(p, 2) if j - i == 4}
            check(all(abs(3 * z - t) > 3 for z in pivots))
            # Any flex receiving two claims from same-parity pivots
            # is integral, so only integral periods matter for four.
            for period in range(28, 85):
                candidates = [z for z in pivots if (3 * z - t + 3) % period <= 6]
                check(len(candidates) <= 3)
            count += 1
    for n in range(14, 25):
        for parity in range(2):
            rows = [(i, -(j // 2), -(k // 2)) for _, i, j, k in labels.split(n, 28 - n, parity)]
            for shape in expensive(rows):
                marked = [p[0] for p in shape]
                # Four marks require two disjoint pairs of pivot
                # intervals touching two flexes separated by N/3.
                for a, b, c, d in combinations(sorted(marked), 4):
                    if b - a > 2 or d - c > 2:
                        continue
                    if n % 2 and (a == b or c == d):
                        continue
                    check(3 * (c - b + 2) < n)
                count += 1
    print("PASS rank and split peak boxes by intervals", count)


def verify():
    audit_chains64.verify()
    replay()
    secondary()
    audit_sums65.replay(64, 46, 46, 59)
    for m in (45, 46):
        for size in range(23, 31):
            for shift in range(1 + int(size % 2 == 0)):
                audit_arc65.packing(64, m, 45, size, shift)
        prices = [3, 15, 32, 57, 78, 102]
        rest = audit_population67.packing(64, m, prices)
        check(rest == (63 if m == 45 else 51))
        small, high = ((438, 462) if m == 45 else (450, 468))
        limit = (4092 - 3 * m * (64 - m)) // 6
        a = audit_exclusive68.prices(m, 33, 172, small, 172)[limit]
        largest = 172 if m == 45 else 176
        b = audit_exclusive68.prices(m, 33, largest, high, largest)[limit]
        if m == 45:
            check(audit_exclusive68.prices(m, 33, 172, 456, 172)[limit] == 456)
            bill = max(a + 15 + F(147, 2), max(456 + 15, b + 10) + rest)
        else:
            bill = max(a + 15 + 69, b + 15 + 52)
        check(bill == 535 < 264 + 60 * F(96497, 21360))
        print("PASS reverse pricing", m, a, b, bill)


if __name__ == "__main__":
    verify()
