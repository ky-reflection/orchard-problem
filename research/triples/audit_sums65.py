"""Rank sums via pair completions and layers via repeated removal."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb

import audit_exclusive68
import audit_middle60
import audit_population67
from audit_120 import check


@cache
def columns(heights, k):
    answer = [0]
    for r in range(1, k + 1):
        answer.append(answer[-1] + sum(a >= r for a in heights))
    return answer


@cache
def mark_price(s, t, k, order, low=(), high=()):
    c, d = t + 1 - s, 2 * s - 2 - t
    check(0 < c <= d)
    best = 0
    for h in ([order - s + 1] if order else range(d + 1)):
        levels = []
        widths = []
        for a, cut in ((c, low), (d, high)):
            levels.extend(audit_middle60.peel(a, d if order else h, cut))
            for j in range(1, a, 3):
                widths.append(sum(
                    1 for gap in range(j, j + 3) for i in range(a)
                    if a - h <= gap + 2 * i < a and a - gap - 2 * i not in cut
                ))
        budget = columns(tuple(widths), k)
        prices = columns(tuple(levels), k)
        for both in range(k + 1):
            top = 0
            for common in range(both + 1):
                split = both - common
                use = min(budget[common], ((s + 18) // 5) * common, 2 * h * common)
                if order:
                    use = min(use, common * ((order + 5 + 2 * (6 + 6)) // 8))
                use += min(prices[split], split * ((s + 9) // 4))
                top = max(top, use)
            if order or h == d:
                top = min(top, budget[both])
            best = max(best, top + (k - both) * ((2 * d + 1) // 5))
    return best


def replay(n, m, s, first):
    k, ell = n - m, n - s
    f = comb(n, 2) - 3 * (n * (n - 3) // 6 + 2)
    S = 3 * s - 3
    pairs = Counter(i + j for i, j in combinations(range(s), 2))
    least = [10**4, 10**4]
    for q in range(s, S + 2):
        for t in range(first, S // 2 + 1):
            degree = Counter()
            for j, v in pairs.items():
                degree[(t - j) % q] += v
            tangents = sum(
                j != i and (2 * j + i - t) % q == 0 for j in range(s) for i in range(s)
            )
            occupied = sum(degree[i] for i in range(s)) - tangents
            check(occupied % 3 == 0)
            missing = comb(s, 2) - occupied
            low = max(missing - f, (missing + ell * (s + 1 - ell) - f + 2) // 3)
            if low > ell * (s // 2):
                continue
            free = sorted((v for i, v in degree.items() if i >= s), reverse=True)
            many = int(t + q <= S)
            if many:
                cap = k * ((q + 45) // 8)
                spares = [
                    sum(free[:a - s]) for a in range(s, min(m, q) + 1)
                    if (n - a) * (2 * a - n + 1) <= f + 2 * cap
                ]
                if not spares:
                    continue
                extra = max(spares)
                limit = min(cap, (k * (q + 39) + tangents) // 8)
                if limit + extra >= low:
                    check(q < 2 * (s - 1))
                    limit = min(limit, mark_price(s, t, k, q) + tangents)
            else:
                extra = sum(free[: m - s])
                limit = mark_price(s, t, k, 0) + tangents
            check(extra + limit < low, n, m, s, q, t, extra, limit, low)
            least[many] = min(least[many], low - extra - limit)
    print("PASS pivot and width counts", n, m, s, "one and several", least)


def totals():
    for m, cap, one, rest in [(46, 504, 183, 81), (47, 516, 185, 69), (48, 534, 187, 51)]:
        U = (4221 - 3 * m * (65 - m)) // 6
        check(audit_exclusive68.prices(m, 34, 181, cap, one)[U] == cap)
        check(audit_population67.packing(65, m, [3, 15, 32, 57, 78, 102, 138, 162]) == rest)
        check(cap + 15 + rest == 600 < 4160 + 192 - 61 * (66 - F(96497, 21360)))
    print("PASS forward charges through 48 at 65")


if __name__ == "__main__":
    for m in (46, 47, 48):
        replay(65, m, 46, 62 + m - 46)
        if m > 46:
            replay(65, m, 47, 0)
    totals()
