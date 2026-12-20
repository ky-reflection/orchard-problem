"""Replay the tight primary prices and spare fees at 42 of 61."""

import csv
from collections import Counter
from itertools import combinations
from math import isqrt
from pathlib import Path

import audit_finish41 as prev
import audit_pivots62 as alt
import singles61
import smooth41
from audit_120 import check


def width(v):
    grid = max(18, isqrt(12 * v - 4) + 1)
    if v < 100:
        return grid
    for j, end in enumerate((102, 108, 113, 117, 121), 35):
        if v <= end:
            return max(j, grid)
    return max(40, grid)


def windows():
    for m in range(36, 43):
        for kind, t, data in prev.boxes(m, last=55):
            if m == 42 and (kind == "split" or kind == "path" and t >= 54):
                continue
            if len(data) < 100:
                continue
            special = len(data) > 136
            for box, j in alt.outer64.corners(data, 100):
                check(j >= width(min(len(box), 121)))
                if len(box) >= 113 and j <= 37:
                    special = True
            if not prev.within(m, kind, t, data, 2460):
                cap = 2552 if m == 41 and kind == "path" and t == 55 else 2478
                check(prev.within(m, kind, t, data, cap), m, kind, t)
                special = True
            if special:
                prev.deleted(m, kind, t, 49)
                prev.deleted(m, kind, t, 52, limit=8)
    prev.deleted(41, "path", 55, 61)
    print("PASS repeated-path and pivot replay at 42")


def partitions():
    for unit, slope, mark in [(4, 51, 17), (8, 103, 48)]:
        def price(v):
            return unit * (6 * v - 42) - slope * (width(v) - 9)

        best = {(0, 0): 0}
        for total in range(158):
            for count in range(4):
                if (total, count) not in best:
                    continue
                raw = best[total, count]
                if count == 3 or count == 2 and total <= 141:
                    if unit == 4:
                        check(raw + 6 * mark <= 1335)
                    elif count == 3 or total <= 136:
                        check(raw + 6 * mark <= 2460)
                    else:
                        check(raw + 4 * mark <= 2478)
                        if total <= 138:
                            for v in range(21, total // 2 + 1):
                                cost = price(v) + price(total - v) + 6 * mark
                                if cost > 2460:
                                    check(v == 24 and total == 137 and cost <= 2484)
                for v in range(21, 158 - total):
                    index = total + v, min(3, count + 1)
                    best[index] = max(best.get(index, -10000), raw + price(v))
    print("PASS forward partitions at 42")


def spare_fees():
    for file in ("smooth41.csv", "longlist61.csv"):
        with Path(__file__).with_name(file).open(encoding="ascii") as f:
            for t, q, _, field, *_ in list(csv.reader(f))[1:]:
                t, q = int(t), int(q)
                if file == "longlist61.csv" and t != 55:
                    continue
                ranked = []
                for i, j in combinations(range(41), 2):
                    z = t - i - j
                    if q and z % q <= 40:
                        continue
                    if z < 0:
                        ranked.append((1, 40 - j, 40 - i, z))
                    if z > 40:
                        ranked.append((0, i, j, z))
                charges = singles61.unpack(field, len(ranked))
                peak = 0
                for order in [q] if q else range(121 - t, 84):
                    totals = Counter()
                    for (_, _, _, z), fee in zip(sorted(ranked), charges):
                        totals[z % order] += 100000 - fee
                    peak = max(peak, max(totals.values()))
                check(peak == smooth41.literal(t, q, field))
    print("PASS spare charges by pair completions")


if __name__ == "__main__":
    spare_fees()
    partitions()
    windows()
