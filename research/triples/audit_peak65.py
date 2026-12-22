"""Check the two exclusive sets by raw budgets and forward prices."""

from fractions import Fraction as F

from audit_120 import check
from audit_exclusive68 import budgets, prices
from audit_population67 import packing


def verify():
    check([prices(45, 34, 180, M)[253] for M in (498, 504)] == [498, 504])
    smaller = packing(65, 45, [3, 15, 32, 57, 78, 102, 138, 162])
    check(smaller == 84)
    primary, secondary = budgets(65, 45), budgets(65, 29)
    best = 0
    for u, a, p in primary:
        for w, b, q in secondary:
            if 6 * (u + w) > 65 * 64 + 61 - 3 * 45 * 20 + 3 * 9 * 20 + 9 * 8:
                continue
            if 2 * a + 2 * b + 36 * 20 > 36 * 44 + 20 * 28 + 61:
                continue
            check(p + q < 576 or (p, q) == (504, 72))
            best = max(best, p + q + 30 - 5 * (p == 504))
    demand = 65 * 64 - 61 * (66 - F(96497, 21360)) + 192
    check(514 + smaller < best == 601 < demand)
    print("PASS raw budgets at 65,45", len(primary), len(secondary), "gap", demand - best)


if __name__ == "__main__":
    verify()
