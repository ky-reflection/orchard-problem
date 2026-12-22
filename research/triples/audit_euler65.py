"""All orientations with high neighbours, including mixed quadrilaterals."""

from fractions import Fraction as F
from math import comb

import audit_rays65
import polyfan_side_audit as side
from audit_120 import check


class Audit(audit_rays65.Audit):
    filename = "euler65.csv"
    columns = [(48, 3), (48, 5), (54, 3), (54, 5)]
    high = True
    corner_count = 386


def reserves():
    cols, den, table = side.read(Audit.filename)
    for j, (p, r2) in enumerate(cols):
        X, E, A = (F(table[key][j], den[j]) for key in ("X", "E", "A"))
        for n in range(60, 66):
            f = comb(n, 2) - 3 * (n * (n - 3) // 6 + 2)
            target = 2 * comb(n, 2) - (2 + X + 4 * E) * f + 12 * E
            # All possible widths on the line. Each row has the same
            # reserve requirement after normalizing by the number of sites.
            minimum = 1000
            for h in range(4, 14):
                cap = h * (n - h) // 2
                credit = (X + 4 * E) * comb(h, 2) + 4 * (h - 3) * E - 2 * h * A
                price = max(
                    F(max(0, 24 * v - p * (w + (2 * v - 1) // w - 8) - 168), 4 * v)
                    for w in range(2, h - 1)
                    for v in range(8, cap + 1)
                )
                minimum = min(minimum, credit - cap * price)
            check(minimum > 0)
            print("PASS high-line floor", n, p, r2, target + minimum)


if __name__ == "__main__":
    side.main(rim=True, corner=Audit())
    reserves()
