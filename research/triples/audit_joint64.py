"""Forward prices and undeleted double budgets at 64."""

from fractions import Fraction as F
from itertools import product

import audit_exclusive68 as replay
import audit_population67
import joint64
from audit_120 import check


def verify():
    check(replay.prices(43, 33, 190, 420)[230] == 420)
    for m, (primary, end, cost) in joint64.ROWS.items():
        P = replay.budgets(64, m)
        check(max(v for _, _, v in P) == primary)
        prices = [0, 9, 24, 45, 66, 90, 126, 150, 186]
        extra = audit_population67.packing(64, m, prices[:end - 20], common_nine=True)
        check(cost == extra)
        check(1951 * (primary + 9 + extra) < 1951 * 264 + 60 * 8065)
        for a in range(end + 1, 74 - m):
            A = replay.budgets(64, a)
            observed = set()
            for i in range(m + a - 64, 10):
                x, y = m - i, a - i
                for (u, d, v), (w, e, z) in product(P, A):
                    if 6 * (u + w) + 3 * m * (64 - m) > 4092 + 3 * i * y + i * (i - 1):
                        continue
                    if m + a == 73 and x * y > 60 + x * (m - 1) + y * (a - 1) - 2 * (d + e):
                        continue
                    observed.add((v, z))
            check(max(v + z for v, z in observed) == joint64.JOINT[m, a])
            check(all(v + z <= 504 or (v, z) == (426, 84) for v, z in observed))
            total = max(v + z + (25 if v == 426 else 30) for v, z in observed)
            check(max(534, total) < 264 + 60 * F(96497, 21360))
            print("PASS raw joint rates", 64, m, a, len(observed))


if __name__ == "__main__":
    verify()
