"""Oriented checks for the separate ear and mark prices."""

from fractions import Fraction as F
from itertools import product
from math import comb

import audit_compact60
import audit_faces67
import audit_population67
import polyfan_side_audit as side
from audit_120 import check


def polygons(p, d, single, double, restore):
    # Cyclic degrees of the retained triangulation. Each boundary
    # edge can have carried at most one of the original ears.
    checked = 0
    for degrees in ((2, 2, 2), (2, 3, 2, 3), (2, 3, 3, 2, 4)):
        k = len(degrees)
        for attached in product((0, 1), repeat=k):
            t = [attached[i - 1] + attached[i] for i in range(k)]
            runs = [deg + u for deg, u in zip(degrees, t)]
            if min(runs) < 3 or max(runs) > 5:
                continue
            excess = 0
            for r, u in zip(runs, t):
                deduct = {3: 4 * d, 4: (p - 24) * d - 8 * restore, 5: 2 * (p - 28) * d}
                excess += 2 * d * (p - 24 + (p - 28) * (r - 4)) - u * deduct[r]
            for hits in product(*[(0, 1) if r == 5 else (0,) for r in runs]):
                if any(flag and hits[i] and hits[(i + 1) % k] for i, flag in enumerate(attached)):
                    continue
                cost = sum((double if u == 2 else single) for h, u in zip(hits, t) if h)
                check(excess >= 8 * cost, degrees, attached, hits, p)
                checked += 1
    return checked


class Audit(audit_faces67.Audit):
    filename = "rays65.csv"
    columns = [(p, 3) for p in (48, 49, 50, 51, 52, 53, 54, 56, 58)] + [(48, 5)]
    per_ear = True

    def replay(self, direct):
        super().replay(direct)
        total = 0
        for i, (p, _) in enumerate(self.columns):
            d = direct.DEN[i]
            payment = direct.TABLE["+pay"][i]
            restore = direct.TABLE["+restore"][i]
            double = direct.TABLE["+double"][i]
            # Verify the surplus separately for each original run.
            check((2 * p - 60) * d >= 8 * payment)
            check((p - 32) * d + 8 * restore >= 8 * payment)
            check(0 <= double <= 2 * payment and 4 * restore >= d)
            check(double <= min(3 * d, d + 2 * restore))
            total += polygons(p, d, payment, double, restore)
        print("PASS short retained polygons", total)
        print("PASS surplus at all ear ends", len(self.columns), "columns")


def totals():
    for n, expected in ((61, 291), (62, 348)):
        top = n * (n - 1) // 180
        best = 0
        for a in range(top + 1):
            for b in range(top - a + 1):
                for c in range(top - a - b + 1):
                    seq = a * [26] + b * [25] + c * [24]
                    if all(
                        audit_compact60.load(n, sum(seq[:q])) <= 9 * comb(q, 2)
                        for q in range(1, len(seq) + 1)
                    ):
                        best = max(best, 39 * a + 18 * b + 9 * c)
        check(best == expected)
    low = [0, 9, 24, 45, 66, 90, 126, 150, 186, 234]
    high = [3, 15, 32, 57, 78, 102, 138, 162, 198, 246]
    for n, m, first, bill in ((63, 45, 513, 588), (65, 44, 471, 600)):
        old = first + audit_population67.packing(n, m, low[:-1])
        check(old == (576 if n == 63 else 564))
        check(first + 6 + audit_population67.packing(n, m, high) == bill)
        f = comb(n, 2) - 3 * (n * (n - 3) // 6 + 2)
        check(bill < n * (n - 1) - f * (66 - F(96497, 21360)) + 192)
    print("PASS four independent packing comparisons")


if __name__ == "__main__":
    side.main(rim=True, corner=Audit())
    totals()
