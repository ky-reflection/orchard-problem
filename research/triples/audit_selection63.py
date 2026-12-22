"""Replay the 46-point counts using pair sums and actual oval pairs."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb

import audit_exclusive68
import audit_middle60
import audit_population67
import middle60
from audit_120 import check


def rank(n, s, last):
    # Sum one extension per unordered pair, then remove the tangencies.
    pairs = Counter(i + j for i, j in combinations(range(s), 2))
    total = 0
    ell = n - s
    z = s + 1 - ell
    f = comb(n, 2) - 3 * (n * (n - 3) // 6 + 2)
    inside = f - ((ell + 1) // 2 if n % 2 == 0 else 0)
    end = 3 * (s - 1)
    for q in range(s, end + 2):
        # The last modulus also covers arbitrarily large and infinite orders.
        for t in range(q):
            degree = Counter()
            for a, count in pairs.items():
                degree[(t - a) % q] += count
            tangents = sum(
                i != j and (2 * j + i) % q == t for j in range(s) for i in range(s)
            )
            used = sum(degree[i] for i in range(s)) - tangents
            check(used % 3 == 0)
            missing = comb(s, 2) - used
            if missing > ell * (s // 2) + inside:
                continue
            free = sorted((a for i, a in degree.items() if i >= s), reverse=True)
            for m in range(s, last + 1):
                k = n - m
                if t + q <= end:
                    bounds = []
                    for spare in range(min(q, m) - s + 1):
                        cap = k * ((q + 45) // 8)
                        if (ell - spare) * (z + 2 * spare) > 2 * cap + f:
                            continue
                        correction = sum(3 * (j - 1) * (4 - j) for j in (2, 3))
                        offered = min(cap, (k * (q + 15 + 2 * correction) + tangents) // 8)
                        bounds.append(sum(free[:spare]) + offered)
                    if not bounds:
                        continue
                    limit = max(bounds)
                else:
                    c = min(t, end - t) - s + 1
                    d = s - 1 - c
                    check(0 < c <= d)
                    limit = audit_middle60.aggregate(c, d, k) + tangents + sum(free[: m - s])
                check(
                    missing - limit > inside or missing + ell * z - 3 * limit > f,
                    q, t, m, limit,
                )
                total += 1
    print("PASS direct pair completions", n, s, total)


def ends(N, x, cutoff):
    high = [(p, q, d) for p, q, d in middle60.options(N, x, 1) if p + q > cutoff]
    check(all(p and q > d and p + q == cutoff + 1 for p, q, d in high))
    gaps = {q: audit_middle60.gap_lists(N, q) for _, q, _ in high}
    H = N - x
    best = 0
    for sigma in range(1 + int(N % 2 == 0)):
        # Generate pairs first, including a repeated oval point at a fold.
        records = []
        for i in range(N):
            for j in range(i, N):
                z = (sigma - i - j) % N
                if (z < H) == (i == j):
                    continue
                for e in {(i - j) % N, (j - i) % N}:
                    records.append((z, e, i, j))
        first, last, mixed = set(), set(), set()
        needs_tangent = True
        for z, e, i, j in records:
            for w, f, a, b in records:
                span = w - z + N * (i == j)
                if not 0 < span < N:
                    continue
                for p, q, d in high:
                    if (i == j) + (a == b) != d or span + 1 + max(2 * p, 3 * p - 6) > N:
                        continue
                    if any(
                        span == s and t + e + f == N
                        and (i != j or N - z <= g) and (a != b or w - H + 1 <= g)
                        for s, t, g in gaps[q]
                    ):
                        first.add((i, j))
                        last.add((a, b))
                        needs_tangent &= d > 0
                        if i == j:
                            mixed.add(i)
                        if a == b:
                            mixed.add(a)
        peak = min(len(first), len(last))
        if needs_tangent:
            peak = min(peak, len(mixed))
        best = max(best, peak)
    return best


def totals():
    old = [0, 9, 24, 45, 66, 90]
    new = [3, 15, 32, 57, 78, 102]
    for m, one, two, limit, price in [
        (46, 181, 181, 504, 504),
        (47, 181, 181, 504, 504),
        (48, 181, 181, 516, 516),
        (49, 181, 181, 552, 552),
        (50, 189, 189, 570, 570),
        (51, 198, 189, 552, 576),
    ]:
        cap = (3963 - 3 * m * (63 - m)) // 6
        check(price == audit_exclusive68.prices(m, 33, two, limit, one)[cap])
        initial = price + 9 + audit_population67.packing(63, m, old)
        bill = price + 15 + audit_population67.packing(63, m, new)
        check(initial <= 585 < F(6899 + 2554, 16))
        check(bill <= F(1185, 2) < F(4225763, 7120))
    print("PASS forward class and packing prices at 63")


if __name__ == "__main__":
    rank(63, 46, 51)
    check([ends(N, 46 - N, 14) for N in (26, 27, 28)] == [0, 4, 6])
    print("PASS actual oval endpoint counts")
    for m, u, price, order, count in (
        (50, 50, 570, 91, 16), (51, 50, 552, 99, 33), (51, 51, 552, 99, 73)
    ):
        audit_population67.degrees(m, u, n=63, limit=price, expected=(order, count))
    totals()
