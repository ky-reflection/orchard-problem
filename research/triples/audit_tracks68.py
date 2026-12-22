"""Separate checks of the chord budgets, the split endpoints and two-path degrees."""

from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
import numpy as np

import audit_middle60 as replay
from audit_120 import check
from pair_profile import sites
import fan_labels_dense_audit as dense


@cache
def parallel(c, k):
    d = 48 - c
    best = 0
    for h in range(d + 1):
        widths = replay.peel(c, h) + replay.peel(d, h)
        slots = 0
        for j in range(k + 1):
            if j:
                slots += sum(size >= j for size in widths)
            cost = min(slots, 14 * j)
            for b in range(k - j + 1):
                best = max(
                    best, cost + b * min(13, 2 * h) + (k - j - b) * ((2 * d + 1) // 5)
                )
    return best


def rank(n=68, top=53):
    sums = Counter(i + j for j in range(49) for i in range(j))
    tests = 0
    outside = n - 49
    z = 50 - outside
    f = comb(n, 2) - 3 * (n * (n - 3) // 6 + 2)
    inside = f - ((outside + 1) // 2 if n % 2 == 0 else 0)
    # The order 145 represents every larger order and infinite order.
    for h in range(49, 146):
        for t in range(h):
            multiplicity = Counter()
            for a, v in sums.items():
                multiplicity[(t - a) % h] += v
            tangents = sum(
                i != j and (i + 2 * j) % h == t for i in range(49) for j in range(49)
            )
            missing = comb(49, 2) + tangents - sum(multiplicity[z] for z in range(49))
            check((comb(49, 2) - missing) % 3 == 0)
            if missing > outside * 24 + inside:
                continue
            free = sorted((v for z, v in multiplicity.items() if z >= 49), reverse=True)
            for m in range(49, top + 1):
                k = n - m
                if t + h <= 144:
                    # Enumerate the actual number of additional grid points.
                    bounds = []
                    for w in range(m - 48):
                        cap = k * ((h + 45) // 8)
                        if (outside - w) * (z + 2 * w) > 2 * cap + f:
                            continue
                        saving = sum(3 * (j - 1) * (4 - j) for j in (2, 3))
                        marks = min(cap, (k * (h + 5 * 3 + 2 * saving) + tangents) // 8)
                        bounds.append(sum(free[:w]) + marks)
                    if not bounds:
                        continue
                    limit = max(bounds)
                else:
                    c = min(t, 144 - t) - 48
                    check(0 < c <= 24)
                    limit = parallel(c, k) + tangents + sum(free[: m - 49])
                check(
                    missing - limit > inside or missing + outside * z - 3 * limit > f,
                    h,
                    t,
                    m,
                    limit,
                )
                tests += 1
    print("PASS direct 49-point pair counts", n, tests, flush=True)


def oval():
    # Reconstruct the endpoint pairs from all lifts in an interval
    # shorter than a full turn. The unique tangent is an endpoint.
    gaps = replay.gap_lists(30, 8)
    ends = set()
    for start in range(-29, 11):
        for stop in range(30):
            if (start < 0) + (stop >= 11) != 1:
                continue
            for span, travel, jump in gaps:
                if stop - start != span or span + 1 + 18 > 30:
                    continue
                if start < -jump or stop > 10 + jump or travel >= 30:
                    continue
                ends.add((start if start < 0 else stop) % 30)
    totals = [
        sum((sigma - 2 * i) % 30 in ends for i in range(30)) for sigma in range(30)
    ]
    check(max(totals) == 8)
    print("PASS mixed tangent inventory", sorted(ends), max(totals))


@cache
def counts(x, y):
    # Each triple gives two partners to each of its entries.
    table = np.zeros((4, 3 * x + 1, x + y), dtype=np.int32)
    for i, j, z in combinations(range(x + y), 3):
        b = (i >= x) + (j >= x) + (z >= x)
        row = table[b, i + j + z - b * x]
        row[i] += 2
        row[j] += 2
        row[z] += 2
    return table


def paths(m, u):
    rejected = grids = 0
    for x in range(8, u - 3):
        y = u - x
        for t in range(2 * x + y):
            if dense.priced(sites(x, y, 1, t), 630):
                continue
            rejected += 1
            check(x >= y)
            table = counts(x, y)
            for h in range(x, 3 * x + 1):
                aa = table[1, t % h :: h].sum(axis=0)
                if h >= 46:
                    # Even including every possible BBB residue at once
                    # as separate alternatives, none passes the degree test.
                    bb = table[3]
                    if h < len(bb):
                        bb = bb.copy()
                        for j in range(h, len(bb)):
                            bb[j % h] += bb[j]
                    cost = np.maximum(1, 2 * u - 69 - aa - bb[:h]).sum(axis=1) + 68 - u
                    check(int(cost.min()) > 128, m, x, t, h)
                if h == x and m == u:
                    continue
                if np.maximum(1, 2 * u - 69 - aa).sum() + 68 - u > 128:
                    continue
                grids += 1
                check(h in (x, x + 1))
                pairs = comb(u, 2) - int(aa.sum()) // 2
                for p in range(y // 2 + 1):
                    for q in range(h + 1):
                        if 2 * q > h + 2 or (
                            p and (3 * p + q > h + 6 or 3 * p + 8 * q > 2 * h + 29)
                        ):
                            continue
                        check(
                            pairs
                            - (68 - m) * (p + q)
                            - (m - u) * (u // 2)
                            + (69 - u) // 2
                            > 64
                        )
    print("PASS direct path degrees", m, u, rejected, grids)
    return rejected


def small_boxes():
    from polyfan_flex_boxes import domains
    from side_boxes_audit import masks

    for m in (21, 22):
        peak = 0
        for kind, z, cells in domains(m):
            if kind == "pair":
                height = (z * (z - 5) // 2 + 13) // 2
                cells = [
                    (i, j, -i - j)
                    for i in range(height // 2)
                    for j in range(i + 3, i + z - 2)
                ]
            if len(cells) < 21:
                continue
            adj = [
                sum(
                    1 << i
                    for i, row in enumerate(cells)
                    if sum(abs(a - b) for a, b in zip(t, row)) == 2
                )
                for t in cells
            ]
            cols = [list(masks(col)) for col in zip(*cells)]
            seen = set()
            for x, X in cols[0]:
                for y, Y in cols[1]:
                    if (X & Y).bit_count() < 21:
                        continue
                    for w, W in cols[2]:
                        mask = X & Y & W
                        count = mask.bit_count()
                        minimum = max(21, 2 * (x + y + w) - 13)
                        if count < minimum:
                            continue
                        for i in range(count - minimum + 1):
                            for drop in combinations(
                                [j for j in range(len(adj)) if mask >> j & 1], i
                            ):
                                bits = mask - sum(1 << j for j in drop)
                                if bits in seen:
                                    continue
                                seen.add(bits)
                                deg = [
                                    (s & bits).bit_count()
                                    for j, s in enumerate(adj)
                                    if bits >> j & 1
                                ]
                                v = len(deg)
                                if kind == "pair" and 2 * v > z * (z - 5):
                                    continue
                                j = 3 * v - sum(deg) // 2
                                val = 12 * (v - 2 * j + 11) + 5 * min(6, deg.count(5))
                                check(
                                    val - min(6, deg.count(5)) <= (0 if m == 21 else 12)
                                )
                                peak = max(peak, val)
                                if val > 0:
                                    check(v >= 23)
                                    if m == 21:
                                        check(
                                            kind == "circle"
                                            and z[0] == 21
                                            and z[1] % 3 != 0
                                        )
        check(peak == (3 if m == 21 else 15))
        print("PASS small half-price masks", m, peak)


def secondary_packing():
    # Dynamic programming with explicit inside loads, in halves.
    prices = (3, 15, 36, 57, 78, 102, 138, 162, 198, 246)

    def balanced(s, v):
        q, r = divmod(v, s)
        return s * q * (q - 1) // 2 + r * q

    for m, cap, low in zip(
        range(47, 54), (282, 198, 162, 138, 102, 78, 57), (63, 39, 27, 18, 15, 24, 15)
    ):
        k = 68 - m
        for maximum, want in [(k + 9, cap), (22 if m >= 52 else 21, low)]:
            states = {(maximum, 0, 0): 0}
            best = 0
            for q in range(1, 61):
                more = {}
                for (last, total, b), value in states.items():
                    for a in range(21, last + 1):
                        z = total + a
                        cnt = b + (a == 21)
                        need = min(
                            balanced(m, i) + balanced(k, z - i)
                            for i in range(9 * q + 1)
                        )
                        if need + comb(cnt, 2) > 9 * comb(q, 2):
                            continue
                        key = (a, z, cnt)
                        more[key] = max(more.get(key, 0), value + prices[a - 21])
                states = more
                if not states:
                    break
                best = max(best, max(states.values()))
            check(not states and best == want, m, best, want)
        print("PASS secondary packing", m, cap, low)


if __name__ == "__main__":
    small_boxes()
    secondary_packing()
    rank()
    oval()
    check(paths(52, 52) == 33)
    check(paths(53, 52) + paths(53, 53) == 103)
