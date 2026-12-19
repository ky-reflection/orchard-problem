"""Alternate pair completions, layer peeling, pivot and interval checks at 64."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb

import audit_exclusive68
import audit_near64
import audit_population67
import audit_sums65
import audit_twopath65
import fan_labels_boxes as labels
import outer64
import twopath65
from audit_120 import check
from side_boxes_audit import masks


def selection(m):
    k = 64 - m
    for t in range(3, 59):
        for q in range(audit_near64.order(m, 46), 137):
            counts, offers = [0] * 46, Counter()
            tangents = 0
            for i, j in combinations(range(46), 2):
                h = (t - i - j) % q
                if h >= 46:
                    offers[h] += 1
                elif h in (i, j):
                    tangents += 1
                else:
                    counts[h] += 1
            if audit_near64.odd_cost(counts) > 120:
                continue
            defect = comb(46, 2) - sum(counts)
            bound = max(defect - 51, (defect - 60 + 18 * 29 + 2) // 3)
            cap = sum(v for _, v in offers.most_common(m - 46))
            check(q < 136 and 8 * (bound - cap) > k * (q + 39) + tangents)
    audit_sums65.replay(64, m, 46, 59)

    tests = 0
    for q in range(audit_near64.order(m, 45), 89):
        for t in range(62, 67):
            internal = tangent = 0
            offers = Counter()
            for i, j in combinations(range(45), 2):
                h = (t - i - j) % q
                if h >= 45:
                    offers[h] += 1
                elif h in (i, j):
                    tangent += 1
                else:
                    internal += 1
            D = comb(45, 2) - internal
            need = max(D - 50, (D - 60 + 19 * 27 + 2) // 3) - tangent

            def price(taken):
                # Rebuild forbidden sums using actual completing ranks.
                low = tuple(
                    t - 44 - s for s in range(t - 45, 0, -1) if (t - s) % q not in offers
                    or (t - s) % q in taken
                )
                high = tuple(
                    s - t for s in range(t + 1, 88) if (t - s) % q not in offers
                    or (t - s) % q in taken
                )
                return audit_sums65.mark_price(45, t, k, q if q < 88 else 0, low, high)

            upper = price(())
            check(upper + sum(v for _, v in offers.most_common(m - 46)) < need)
            for taken in combinations(offers, m - 45):
                remaining = need - sum(offers[z] for z in taken)
                if remaining <= upper:
                    check(price(taken) < remaining, m, q, t, taken)
                    tests += 1
    print("PASS replay with occupied third ranks", m, tests)


def secondary(m, limit):
    count = 0
    for size in range(12, m + 1):
        for kind, cells in labels.models(size):
            if len(cells) < 30 or kind == "circle" and size == m:
                continue
            A, B, C = sorted((
                [(w, s) for w, s in masks(c) if s.bit_count() >= 30]
                for c in zip(*cells)
            ), key=len)
            for a, x in A:
                for b, y in B:
                    if (x & y).bit_count() < 30:
                        continue
                    for c, z in C:
                        mask, j = x & y & z, a + b + c
                        p = mask.bit_count()
                        if p < 30 or 6 * p - 12 * j + 81 <= limit:
                            continue
                        pts = [v for h, v in enumerate(cells) if mask >> h & 1]
                        for v in range(p, 29, -1):
                            base = 6 * v - 12 * j + 66
                            if base + 15 <= limit:
                                break
                            check(base + 3 <= limit)
                            for kept in combinations(pts, v):
                                deg = [
                                    sum(sum(abs(u - w) for u, w in zip(r, s)) == 2 for r in kept)
                                    for s in kept
                                ]
                                if sum(deg) >= 6 * v - 2 * j:
                                    check(2 * base + 5 * min(6, deg.count(5)) <= 2 * limit)
                                count += 1
    print("PASS interval projection check", m, count)


def peak():
    cells = [
        (i, j, k) for i in range(1, 27) for j in range(i + 3, 27)
        for k in range(1, 19) if i + j + k == 36
    ]
    A, B, C = (
        [(w, s) for w, s in masks(c) if s.bit_count() >= 160]
        for c in zip(*cells)
    )
    # A possible extra pivot at rank 2 must have e=17.
    index = cells.index((15, 19, 2))
    counts = []
    for a, x in A:
        for b, y in B:
            for c, z in C:
                mask = x & y & z
                p = mask.bit_count()
                if 6 * p - 12 * (a + b + c) + 66 >= 498:
                    counts.append(p)
                    R = [v for h, v in enumerate(cells) if mask >> h & 1]
                    check(mask >> index & 1)
                    check(sum(sum(abs(u - w) for u, w in zip(cells[index], s)) == 2
                              for s in R) != 5)
    check(sorted(counts) == [168, 170])


def two_paths(m, limit):
    models = {
        (x, m - x, t) for x in range(8, m - 3)
        for t in audit_twopath65.costly(x, m - x, limit)
    }
    check(models == set(outer64.expensive(m, limit)))
    k = 64 - m
    counts = Counter()
    for x, y, t in models:
        for kind, q, g, keys, need in twopath65.survivors(64, m, x, y, t):
            counts[kind] += 1
            data = audit_twopath65.incidence(x, y)
            row = list(map(sum, zip(*(data[key] for key in keys), strict=True)))
            inside = sum(row) // 3
            if kind == "BBB":
                if m == 48:
                    # Sweep all cross counts with at least eight triples outside.
                    debt = sum(max(1, 31 - 2 * c) for c in row)
                    for d in range(8, comb(k, 2) // 3 + 1):
                        for z in range(61):
                            one = comb(k, 2) - 3 * d - z
                            two = 652 - inside - d - one
                            cross = m * k - 2 * one - 2 * two
                            check(cross + 2 * z + debt > 120)
                continue
            check(kind == "shift")
            occupied = set(range(x)) | set(range(g, g + y))
            S = max(occupied) - min(occupied)
            total = t + g
            t0 = min(total - 3 * min(occupied), 3 * max(occupied) - total)
            check(all(k * ((a + 45) // 8) < need for a in range(m, 3 * S - t0 + 1)))
            value = audit_sums65.mark_price(S + 1, t0, k, 0)
            value += sum(2 * i + j == total and i != j for i in occupied for j in occupied)
            for h in range(min(occupied), max(occupied)):
                if h not in occupied:
                    value += min(k, sum(total - h - i in occupied and 2 * i < total - h for i in occupied))
            check(value < need)
    check(counts == ({"shift": 44, "BBB": 22} if m == 47 else {"shift": 16, "BBB": 10}))
    room = (4092 - 3 * m * k) // 6
    check(audit_exclusive68.prices(m, 33, 175, limit, 176)[room] == limit)
    rest = audit_population67.packing(64, m, [3, 15, 32, 57, 78, 87])
    price = max(limit + 15 + rest, 490 + rest if m == 47 else 503 + 29)
    check(price < 264 + 60 * F(96497, 21360))
    print("PASS shifted, parity and forward prices", m, counts, price)


def verify():
    peak()
    for m, limit in ((47, 474), (48, 480)):
        selection(m)
        secondary(73 - m, 40 if m == 47 else 29)
        two_paths(m, limit)


if __name__ == "__main__":
    verify()
