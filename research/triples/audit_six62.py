"""Oriented six-unit prices, reverse boxes and unrestricted two-row offers."""

from itertools import product

import audit_narrow62
import audit_pivots62 as alt
import audit_rates61
import audit_slope61
import audit_turn61
from audit_120 import check


class Audit(audit_turn61.Audit):
    filename = "six62.csv"
    columns = [(52, 12), (54, 12)]


def joined():
    profile = audit_rates61.profile()

    def cost(u):
        return 480 + 20 * u - 13 * (42 + 2 * u - profile[u // 6])

    for a, expected in enumerate((8548, 8668, 8415, 8642), 27):
        best = 0
        for i in range(a - 21, 10):
            x, y, z = 41 - i, a - i, 21 - a + i
            u6 = 62 * 61 + 58 - 3 * 41 * 21 + 3 * y * i + i * (i - 1)
            budget = 40 * x + y * (a - 1) + 58 - x * y + y * z
            for (p, d, c), (q, e, h) in product(
                alt.joint.budgets(62, 41), alt.joint.budgets(62, a)
            ):
                if a > 28 and q < 117:
                    continue
                if 6 * (p + q) <= u6 and 2 * (d + e) <= budget:
                    best = max(best, cost(c) + cost(h))
        check(best == expected, a, best)
        print("PASS full two-row test", 41, a, best)


if __name__ == "__main__":
    audit_turn61.side.main(rim=True, corner=Audit())
    audit_narrow62.primary(41, 1572)
    for m in (29, 30, 41):
        audit_slope61.windows(
            m,
            slope=260,
            unit=120,
            target=20 * (346 if m == 41 else 87),
            minimum=110 if m == 41 else 45,
        )
    joined()
