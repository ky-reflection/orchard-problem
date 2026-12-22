"""Unpruned budgets, oriented corner tests and peeled intervals at 38."""

from fractions import Fraction as F
from itertools import combinations, product

import audit_narrow62
import audit_pivots62 as alt
import audit_rates61
import audit_turn61
from audit_120 import check


class Audit(audit_turn61.Audit):
    filename = "slope61.csv"
    columns = [(F(253, 5), 8), (F(272, 5), 8)]


def windows(m, *, slope=253, unit=80, target=None, minimum=None, marks=alt.marks):
    for kind, t, data in alt.domains(m):
        cap = 5184 if m == 38 else 2450
        if m == 32 and (
            (kind, t) in (("path", 43), ("path", 42), ("split", 10), ("split", 11))
        ):
            cap = 2330
        cap = target(kind, t) if callable(target) else target or cap
        for pts, j in alt.outer64.corners(data, minimum or (85 if m == 38 else 55)):
            max_cost = 120 * len(pts) - slope * (j - 9) - 840 + 6*unit
            if max_cost <= cap:
                continue
            if callable(target) and kind in ("path", "split"):
                pivots = tuple(sorted({z for u in pts for z in data[u]}))
                max_cost -= unit * (6 - marks(m, kind, t, pivots))
                if max_cost <= cap:
                    continue
            nbr = {
                u: {p for p in pts if sum(abs(a - b) for a, b in zip(u, p)) == 2}
                for u in pts
            }
            for r in range((max_cost - cap + 119) // 120):
                for removed in combinations(pts, r):
                    sub = pts.difference(removed)
                    if sum(len(set(col)) for col in zip(*sub)) < j:
                        continue
                    deg = {u: len(nbr[u] & sub) for u in sub}
                    width = sum(6 - v for v in deg.values()) // 2
                    for extra in range(2):
                        raw = 120 * len(sub) - slope * (width + extra - 9) - 840
                        check(raw + 6*unit - 2*slope <= cap)
                        choices = [u for u in sub if extra or deg[u] == 5]
                        if raw + unit * min(6, len(choices)) <= cap:
                            continue
                        pivots = tuple(sorted({z for u in choices for z in data[u]}))
                        check(raw + unit * marks(m, kind, t, pivots) <= cap)
    print("PASS peeled pieces", m)


def joined():
    check(audit_narrow62.pack(38, 61) == 246)
    profile = audit_rates61.profile()

    def cost(u):
        loss = 42 + 2 * u - profile[u // 6]
        return 480 + 20 * u - 13 * loss

    for a, cap in enumerate((336, 7123, 7470, 7514), 29):
        best = 0
        for i in range(a - 23, 10):
            x, y, z = 38 - i, a - i, 23 - a + i
            budget = 61 * 60 + 57 - 3 * 38 * 23 + 3 * i * y + i * (i - 1)
            E = 37 * x + (a - 1) * y + 57 - x * y + z * y
            for (u, d, p), (v, e, q) in product(
                alt.joint.budgets(61, 38), alt.joint.budgets(61, a)
            ):
                if 6 * (u + v) > budget or 2 * (d + e) > E:
                    continue
                if a == 29:
                    best = max(best, p + q)
                    continue
                secondary = cost(q)
                if a == 32:
                    if E - 2 * d < 464:
                        secondary = min(secondary, 2330)
                    elif E - 2 * d < 600:
                        secondary = min(secondary, 2450)
                    else:
                        secondary = min(secondary, 2902)
                best = max(best, min(5184, cost(p)) + secondary)
        check(best == cap, a, best)
        print("PASS unpruned comparison", a, best)


if __name__ == "__main__":
    audit_turn61.side.main(rim=True, corner=Audit())
    audit_narrow62.primary(38, 1144)
    windows(32)
    windows(38)
    joined()
