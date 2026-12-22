"""Alternate degree, packing and price checks at 66 and 67."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb

import numpy as np

import audit_middle60
import audit_tracks68
import fan_labels_dense_audit as dense
from audit_120 import check
from pair_profile import sites


def degrees(m, u, *, n=67, limit=678, expected=None):
    check(n % 2 == 1)
    f = comb(n, 2) - 3 * (n * (n - 3) // 6 + 2)
    if expected is None:
        check(n == 67 and limit == 678)
        expected = (99 if m == 53 else 107, 24 if u == 53 else 64)
    # Determine the least closed order directly from all occupancies.
    H = min(
        q
        for q in range(u, 180)
        for a in range(u, min(m, q) + 1)
        if (n - a) * (2 * a - n + 1) <= f + 2 * (n - m) * ((q + 45) // 8)
    )
    check(H == expected[0])
    stats = Counter()
    for x in range(8, u - 3):
        y = u - x
        targets = [
            i for i in range(2 * x + y) if not dense.priced(sites(x, y, 1, i), limit)
        ]
        if not targets:
            continue
        check(x >= y)
        table = audit_tracks68.counts(x, y)
        b, j = np.nonzero(table.sum(axis=2))
        for i in targets:
            stats["sums"] += 1
            for kind, total in zip(b, j):
                if kind == 1:
                    continue
                delta = kind - 1
                offset = i - total
                # Translate the second origin into the first interval.
                overlap = offset % delta == 0 and 1 - y <= offset // delta < x
                if overlap and abs(delta) == 1:
                    continue
                det = delta * (j - i) + (b - 1) * offset
                allowed = (abs(det) >= H) | ((det == 0) & ((b % 2 == 1) | (not overlap)))
                degree = table[b[allowed], j[allowed]].sum(axis=0)
                check(np.maximum(0, 2 * u - n - 1 - degree).sum() > 2 * f)
                stats["determinants"] += 1
            for h in range(x, 3 * x + 1):
                if h == x and m == u:
                    continue
                paired = table[1, i % h :: h].sum(axis=0)
                spare = 2 * u - n + 1 if h == x else 0
                check(np.maximum(0, 2 * u - n - 1 - paired).sum() + spare > 2 * f)
                stats["periods"] += 1
    check(stats["sums"] == expected[1])
    print("PASS degree counts", m, u, dict(stats))


@cache
def minimum(m, k, q, size):
    def pairs(v, n):
        d, r = divmod(v, n)
        return (n - r) * comb(d, 2) + r * comb(d + 1, 2)

    return min(pairs(i, m) + pairs(size - i, k) for i in range(9 * q + 1))


def packing(n, m, rates, *, common_nine=False):
    k = n - m

    @cache
    def visit(q, size, top, small):
        check(q < 100)
        best = 0
        for j, amount in enumerate(rates, 21):
            if not amount or j > top:
                continue
            s, h, b = q + 1, size + j, small + int(j == 21)
            used = minimum(m, k, s, h) + (0 if common_nine else comb(b, 2))
            if used <= 9 * comb(s, 2):
                best = max(best, amount + visit(s, h, j, b))
        return best

    return F(visit(0, 0, k + 9, 0), 2)


def totals():
    # Prices in halves, indexed from size 21. Compute both independent
    # maxima over all inside loads and add the primary charge.
    low = [0, 9, 24, 45, 66, 90, 126, 150, 186, 234]
    high = [3, 15, 32, 57, 78, 102, 138, 162, 198, 246]
    steep = [0, 0, 12, 33, 50, 76, 108, 132, 166, 210, 246, 292]
    primary = [903, 984, 1098, 1182, 1266, 1278, 1290, 1302, 1350, 1374, 1422]
    for n, start, end, last in (
        (66, 48, 52, [1416, 1392, 1380, 1371, 1394]),
        (67, 44, 54, [1195, 1230, 1371, 1392, 1440, 1428, 1404, 1392, 1419, 1418, 1449]),
    ):
        for m in range(start, end + 1):
            a = F(primary[m - 44], 2)
            upper = a + packing(n, m, steep if m <= 45 else low)
            if m <= 45:
                check(upper < F(310467 + 93069, 608))
                final = upper
                x = F(-11, 4)
            else:
                check(upper < (622 if n == 66 else F(8973, 16)) + F(1277, 8))
                final = a + 6 + packing(n, m, high)
                x = F(-43, 10)
            f = comb(n, 2) - 3 * (n * (n - 3) // 6 + 2)
            check(2 * final == last[m - start])
            check(final < 2 * (comb(n, 2) - f) - f * x - (f - 3) * 64)
    print("PASS 16 independent packing totals")


if __name__ == "__main__":
    audit_tracks68.rank(66, 52)
    audit_tracks68.rank(67, 54)
    check(all(span >= 7 for span, _, _ in audit_middle60.gap_lists(28, 7)))
    audit_tracks68.oval()
    for m, u in ((53, 53), (54, 53), (54, 54)):
        degrees(m, u)
    totals()
