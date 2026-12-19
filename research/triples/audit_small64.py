"""Alternative interval, residue and load checks for small64.py."""

from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb

import audit_population67
import fan_labels_boxes as labels
from audit_120 import check
from side_boxes_audit import masks


def test(rows, limit):
    if len(rows) < 21:
        return 0
    seen = set()
    A, B, C = sorted((
        [(j, m) for j, m in masks(axis) if m.bit_count() >= 21] for axis in zip(*rows)
    ), key=len)
    near = [
        sum(1 << i for i, p in enumerate(rows) if sum(abs(a - b) for a, b in zip(p, q)) == 2)
        for q in rows
    ]
    for a, x in A:
        for b, y in B:
            if (x & y).bit_count() < 21:
                continue
            for c, z in C:
                sites = x & y & z
                j = a + b + c
                v = sites.bit_count()
                fee = 12 * (v + 11 - 2 * j)
                if v < 21 or fee + 30 <= limit or (j, sites) in seen:
                    continue
                check(fee + 6 <= limit)
                seen.add((j, sites))
                choices = [sites]
                if fee + 18 > limit and v >= 22:
                    choices.extend(sites ^ (1 << i) for i in range(len(rows)) if sites >> i & 1)
                for subset in choices:
                    lost = [6 - (adj & subset).bit_count() for i, adj in enumerate(near)
                            if subset >> i & 1]
                    if sum(lost) == 2 * j:
                        check(12 * (len(lost) + 11 - 2 * j) + 5 * min(6, lost.count(1)) <= limit)
    return len(seen)


def intervals():
    count = 0
    for m, proper, circle in ((21, 0, 3), (22, 10, 15), (23, 22, 32), (24, 39, None)):
        for s in range(12, m + 1):
            for kind, rows in labels.models(s):
                cap = circle if kind == "circle" and s == m else proper
                if cap is not None:
                    count += test(rows, cap)
    # For the pair with mixed labels q,q+d,-2q-d try a span of the
    # first coordinate and intersect explicit intervals on the other two.
    for n in (11, 12):
        cap = n * (n - 5) // 2
        for w in range(2, (cap + 13) // 4 + 1):
            sites = [(a, a + d) for d in range(3, n - 2) for a in range(w)]
            for b, x in masks([j for i, j in sites]):
                if x.bit_count() < 21:
                    continue
                for c, y in masks([i + j for i, j in sites]):
                    h = min(cap, (x & y).bit_count())
                    if h >= 21:
                        s = w + b + c
                        check(2 * s - h > 13 or (2 * s - h == 13 and s <= 17))
    print("PASS alternative small intervals", count)


def nine():
    # Join four smaller ranks to five larger ones in complementary residues.
    results = []
    for n in range(21, 27):
        parts = defaultdict(list)
        for row in combinations(range(4, n), 5):
            parts[sum(row) % n].append(row)
        for t in range(1 + int(n % 3 == 0)):
            top = 0
            for front in combinations(range(n - 5), 4):
                for back in parts[(3 * t - sum(front)) % n]:
                    if front[-1] >= back[0]:
                        continue
                    row = front + back
                    edges = sum((i + j + k) % n == t for i, j, k in combinations(row, 3))
                    tangents = {(i, (t - 2 * i) % n) for i in row}
                    score = 3 * edges + 2 * sum(i != j and j in row for i, j in tangents)
                    if score >= 36:
                        check(n == 22 and edges == 8 and score == 36 and all(x % 2 == 0 for x in row))
                    top = max(top, score)
            results.append(top)
    check(results == [32, 33, 36, 32, 33, 35, 32, 32])
    print("PASS complementary residue joins", results)


def costs():
    # Sort by price, allow every integral split of the incidence mass.
    rates = {
        3: (21, 1), 10: (22, 0), 15: (22, 1), 22: (23, 0), 32: (23, 1),
        39: (24, 0), 51: (24, 1), 58: (25, 0), 68: (25, 1), 80: (26, 0), 87: (26, 1),
    }
    minimum = cache(audit_population67.minimum)
    queue = [()]
    peak, bad = 0, 0
    while queue:
        fees = queue.pop()
        r = len(fees)
        m = sum(rates[f][0] for f in fees)
        full = sum(rates[f][1] for f in fees)
        slack = 9 * comb(r, 2) - minimum(44, 20, r, m) - comb(full, 2) + comb(fees.count(15), 2)
        if slack < 0:
            continue
        if sum(fees) > 126:
            if r == 6:
                check(fees[0] == 58 and m == 135)
                # Start with four columns at multiplicity five, then add
                # the other 61 incidences at minimum marginal cost.
                cols = [0] * 16 + [5] * 4
                for _ in range(61):
                    cols[cols.index(min(cols))] += 1
                check(10 + sum(comb(c, 2) for c in cols) > 135)
            else:
                check(r == 9 and (fees.count(15) - slack) * 11 > 64)
            bad += 1
        else:
            peak = max(peak, sum(fees))
        for f in rates:
            if not fees or f <= fees[-1]:
                queue.append(fees + (f,))
    check(bad == 4 and peak <= 126)
    print("PASS replay with all incidence loads", peak, "half units")


def verify():
    intervals()
    nine()
    costs()


if __name__ == "__main__":
    verify()
