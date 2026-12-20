"""Unquotiented replay and independent reducible reserves for crown61."""

from fractions import Fraction as F
from itertools import product
from math import comb

import audit_euler65
import polyfan_side_audit as side
from audit_120 import check


class Audit(audit_euler65.Audit):
    filename = "crown61.csv"
    columns = [(48, 5)]
    crown = True


def verify():
    side.main(rim=True, corner=Audit())
    _, den, table = side.read(Audit.filename)
    x, e, a, c = (F(table[k][0], den[0]) for k in ("X", "E", "A", "+crown"))
    for n, bound in ((61, 539), (62, 570)):
        floor = n * (n - 1) - (n - 4) * (2 + x + 4 * e) + 12 * e
        for h in range(4, 14):
            cap = h * (n - h) // 2
            rate = max(
                F(max(0, 6 * v + 66 - 12 * (w + (2 * v + w - 1) // w)), v)
                for v, w in product(range(8, cap + 1), range(2, h - 1))
            )
            credit = comb(h, 2) * (x + 4 * e) + 4 * e * (h - 3)
            check(credit - 2 * h * a - h * c - rate * cap > bound - floor > 0)
        print("PASS high-line comparison", n, bound)


if __name__ == "__main__":
    verify()
