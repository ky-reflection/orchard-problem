"""Three distinct paths at 47 and 48. See lists60.md."""

from functools import cache
from itertools import permutations, product

import fan_labels_dense_audit as dense
import outer64
import selection63
from audit_120 import check


@cache
def degrees(P, A, t):
    """Partner counts for this literal rank sum, including endpoints."""
    result = [0] * sum(P)
    for row in product(*(range(P[i]) for i in A)):
        if sum(row) != t:
            continue
        if any(A[i] == A[i + 1] and row[i] >= row[i + 1] for i in (0, 1)):
            continue
        for i, j in zip(A, row):
            result[sum(P[:i]) + j] += 2
    return tuple(result)


def debt(rows, start=0, stop=48):
    return sum(max(1, 35 - sum(col)) for col in zip(*(r[start:stop] for r in rows)))


def modular(P, A, t, q):
    return [degrees(P, A, j) for j in range(t % q, 49, q)]


@cache
def common(P, sums):
    rows = [degrees(P, (0, 1, 2), 22)]
    for A, s in zip(((0, 0, 0), (1, 1, 1), (2, 2, 2), (0, 0, 2), (1, 1, 2),
                     (0, 1, 1), (0, 2, 2), (1, 2, 2), (0, 0, 1)), sums, strict=True):
        if s >= 0:
            rows.append(degrees(P, A, s))
    return debt(rows) + 12


def exclude(P):
    raw = degrees(P, (0, 1, 2), 22)
    check(sum(P) == 48 and min(P) >= 15 and max(P) <= 17)
    # No two-equal triple. The step order is at least 30.
    price = 12
    for i, x in enumerate(P):
        start = sum(P[:i])
        price += min(
            debt([raw] + modular(P, (i, i, i), t, q), start, start + x)
            for q in range(30, 50) for t in range(q)
        )
    check(price > 108)
    best = 1000
    for X in set(permutations(P)):
        a, b, c = X
        raw = degrees(X, (0, 1, 2), 22)
        for g in range(a, 27):
            # Only A and B in one step coset. Ignore all debts on C except parity.
            check(selection63.need(60, 48, (a + b) * c // 2) > 12 * 24)
            for q in range(max(g + b, 46), 98):
                rows = [raw] + modular(X, (0, 0, 2), 22 + g, q)
                rows += modular(X, (1, 1, 2), 22 - g, q)
                check(debt(rows, 0, a + b) + c + 12 > 108)
            # All in the same coset. Sort the other two gaps only to truncate.
            for h in range(b, 122):
                for k in range(max(c, 91 - g - h), 122):
                    if min(h, k) > 91:
                        continue
                    shifts = (g - k, h - g, k - h, g, -g, h, -h, k, -k)
                    sums = tuple(22 + v if -22 <= v <= 26 else -1 for v in shifts)
                    best = min(best, common(X, sums))
        common.cache_clear()
    check(best > 108)
    print("PASS ABC debt", P, price, best)


def verify():
    check(dense.lower_order(60, 48, 48) >= 91)
    high = set()
    for m, cap in ((47, 402), (48, 408)):
        count = 0
        for x in range(4, m // 3 + 1):
            for y in range(x, (m - x) // 2 + 1):
                for z in range(y, m - x - y + 1):
                    P = x, y, z
                    for t, v in dense.windows(*P).items():
                        if v <= 138:
                            continue
                        check(47 <= sum(P) <= m and v <= 147)
                        # No other positive piece at this step.
                        for b, c, k in permutations(P):
                            check(dense.top(dense.layers(b)[0]) < 21)
                            for j, w in dense.windows(b, c).items():
                                if j - t >= b or t - j >= k:
                                    check(w < 21)
                        for j, w in dense.windows(*P).items():
                            if abs(t - j) >= max(z, x + y - 1):
                                check(w < 21)
                        for r in range(139, v + 1):
                            if outer64.grid(r) > cap:
                                check(v - r < 21)
                            if outer64.grid(r) > 438 - (12 if m == 47 else 6):
                                check(sum(P) == m == 48)
                                high.add((P, min(t, m - 3 - t)))
                        count += 1
        print("PASS ABC large domains", m, count)
    check(high == {((15, 16, 17), 22), ((16, 16, 16), 22)})
    for P, _ in sorted(high):
        exclude(P)


if __name__ == "__main__":
    verify()
