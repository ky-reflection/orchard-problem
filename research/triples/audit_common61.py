"""Independent common-rank sums, reversed boxes and local charges at 40."""

from fractions import Fraction as F
from itertools import combinations
from functools import cache

import audit_pivots62 as alt
import audit_turn61
import audit_slope61
from audit_120 import check


class Audit(audit_turn61.Audit):
    filename = "common61.csv"
    columns = [(51, F(17, 2))]


def ranks(m, t):
    for q in range(m + 1, 3 * (m - 1) - t + 2):
        pairs = [(i, j, (t - i - j) % q) for i, j in combinations(range(m), 2)]
        triples = [z for z in pairs if z[1] < z[2] < m]
        u = len(triples)
        if u > (199 if m == 40 else 110):
            continue
        deg = [sum(i in z for z in triples) for i in range(m)]
        high = 417 if m == 40 else 204

        # For each suffix and required count, keep the largest
        # degree sum at each attainable sum of indices.
        @cache
        def table(i, k):
            if k == 0:
                return {0: 0}
            if i + k > m:
                return {}
            rows = table(i + 1, k).copy()
            for s, d in table(i + 1, k - 1).items():
                rows[s + i] = max(rows.get(s + i, 0), d + deg[i])
            return rows

        def count(i, k, s, d, row):
            if d - table(i, k).get(s, -1000) > high or d - u >= 225:
                return
            if not k:
                common = sum(a in row and b in row and c in row for a, b, c in triples)
                check(d - u + common >= 225)
                return
            count(i + 1, k, s, d, row)
            count(i + 1, k - 1, s - i, d - deg[i], row | {i})

        for s, lost in table(0, 9).items():
            if (s - 3 * t) % q and not (q + t > 3 * (m - 1) and abs(s - 3 * t) >= q):
                continue
            d = 3 * u - lost
            if m == 40:
                check(d >= 408)
                count(0, 9, s, 3 * u, set())
            else:
                check(d >= 195 and d - u >= 94)
                if t >= 41:
                    check(d >= 201)
        table.cache_clear()
    print("PASS degrees by subset sum", m, t)


def marks(m, k, t, pivots):
    if m == 40 and k == "split" and t >= 16:
        return 2 if t <= 17 else 3
    return alt.marks(m, k, t, pivots)


def cap(m, k, t):
    if m == 40:
        if k == "path":
            return 304 if t >= 55 else 290 if t == 54 else 288
        return 304 if 15 <= t <= 18 else 288
    if k == "path":
        return 83 if t >= 41 else 71 if t == 40 else 69
    return 80 if 11 <= t <= 13 else 72 if t == 10 else 69


if __name__ == "__main__":
    audit_turn61.side.main(rim=True, corner=Audit())
    for m, start in ((30, 40), (40, 55)):
        for t in range(start, start + 4):
            ranks(m, t)
        alt.joint.check_degrees(m)
        audit_slope61.windows(
            m,
            slope=260,
            unit=120,
            target=lambda k, t: 20 * cap(m, k, t),
            minimum=43 if m == 30 else 100,
            marks=marks,
        )
