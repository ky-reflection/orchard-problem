"""The last three-path domains at 62. See finish62.md."""

from functools import cache
from itertools import permutations

import fan_labels_dense_audit as dense
from abc60 import degrees
from audit_120 import check
import slope62


def debt(rows, start=0, stop=49):
    return sum(max(1, 35 - sum(col)) for col in zip(*(r[start:stop] for r in rows)))


def modular(P, A, t, q):
    return [degrees(P, A, j) for j in range(t % q, 52, q)]


def exclude(P, t):
    check(sum(P) == 49 and min(P) >= 15 and max(P) <= 17 and t in (22, 23))
    raw = degrees(P, (0, 1, 2), t)
    price = 13
    for i, x in enumerate(P):
        start = sum(P[:i])
        price += min(
            debt([raw] + modular(P, (i, i, i), r, q), start, start + x)
            for q in range(sum(P[:2]) - 1, 53)
            for r in range(q)
        )
    check(price > 116)

    for X in set(permutations(P)):
        a, b, c = X
        raw = degrees(X, (0, 1, 2), t)

        @cache
        def common(sums):
            rows = [raw]
            labels = (
                (0, 0, 0),
                (1, 1, 1),
                (2, 2, 2),
                (0, 0, 2),
                (1, 1, 2),
                (0, 1, 1),
                (0, 2, 2),
                (1, 2, 2),
                (0, 0, 1),
            )
            for A, w in zip(labels, sums, strict=True):
                if w >= 0:
                    rows.append(degrees(X, A, w))
            return debt(rows) + 13

        for g in range(a, 29):
            for q in range(g + b, 100):
                rows = [raw] + modular(X, (0, 0, 2), t + g, q)
                rows += modular(X, (1, 1, 2), t - g, q)
                if q < 46:  # A pure C triple would force a closed grid of order <= 2q.
                    check(debt(rows) + 13 > 116)
                else:
                    check(debt(rows, 0, a + b) + c + 13 > 116)
            for h in range(b, 121):
                for k in range(max(c, 91 - g - h), 121):
                    if min(h, k) > 60:
                        continue
                    shifts = (g - k, h - g, k - h, g, -g, h, -h, k, -k)
                    sums = tuple(t + d if 0 <= t + d <= 51 else -1 for d in shifts)
                    check(common(sums) > 116, X, t, g, h, k)
        common.cache_clear()
    print("PASS ABC degree", P, t, price)


def verify():
    check(dense.lower_order(62, 49, 49) >= 91)
    check(max(slope62.grid(v) for v in range(21, 153)) <= 6972)
    high = set()
    for x in range(4, 17):
        for y in range(x, (49 - x) // 2 + 1):
            for z in range(y, 50 - x - y):
                P = x, y, z
                for t, v in dense.windows(*P).items():
                    if v > 152:
                        check(sum(P) == 49)
                        high.add((P, min(t, 46 - t)))
    check(high == {((15, 17, 17), 23), ((16, 16, 17), 22), ((16, 16, 17), 23)})
    for P, t in sorted(high):
        exclude(P, t)


if __name__ == "__main__":
    verify()
