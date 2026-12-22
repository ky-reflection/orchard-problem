"""Shared pseudoline pairs in a nonclosed split. See arc65.md."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import comb

import audit72 as audit
import middle60
import selection63 as sel
import tracks68
from audit_120 import check

# Baseline p, permitted total excess, number of retained sets of pairs.
LIMITS = {
    (25, 20): (7, 0, 0),
    (26, 19): (6, 8, 2914),
    (27, 18): (5, 15, 34980),
    (28, 17): (5, 10, 9270),
    (29, 16): (5, 6, 1234),
    (26, 20): (7, 1, 30),
    (27, 19): (6, 8, 4348),
    (28, 18): (6, 6, 1372),
    (29, 17): (6, 2, 52),
    (27, 20): (7, 3, 86),
    (28, 19): (7, 2, 60),
    (29, 18): (7, 0, 0),
}


def increment(a, b):
    # Odd label 2i+1 denotes i+rho, with the same rho throughout.
    return b // 2 - a // 2, b % 2 - a % 2


@cache
def half_mask(a, b, c, d):
    """A bit for each half of (0,1) allowing c*b - a*d > 0."""
    (i, I), (j, J), (k, K), (l, L) = a, b, c, d
    # Coefficients after replacing rho by t/2 and multiplying by four.
    A = K * J - I * L
    B = 2 * (k * J + K * j - i * L - I * l)
    C = 4 * (k * j - i * l)
    mask = 0
    for t in (0, 1):
        start = A * t * t + B * t + C
        slope = 2 * A * t + B
        # Twice the middle Bernstein coefficient is 2*start+slope.
        if max(start, 2 * start + slope, start + slope + A) > 0:
            mask |= 1 << t
    return mask


def chains(N, x, t):
    """Lists in one pseudoline interval, with a common lifted sum."""
    groups = defaultdict(list)
    for i, j in combinations(range(x), 2):
        # A cut h in [x,N-1] puts every lift strictly between h-N and h.
        first = x - N + (t - i - j - x) % N
        for w in range(first, N - 1, N):
            a, b, c = sorted((2 * i, 2 * j, 2 * w + 1))
            groups[a + b + c].append((a, b, c, (i, j)))
    result = defaultdict(list)
    for rows in groups.values():
        ends = {}
        for a, b, c, edge in sorted(rows):
            current = [(a, None, None, 3, (edge,))]
            for (d, e, f), prefixes in ends.items():
                if not (d < a and e > b and f < c):
                    continue
                left, right = increment(d, a), increment(f, c)
                for z, last_l, last_r, mask, path in prefixes:
                    if c // 2 + 1 >= N + (z + 1) // 2:
                        continue
                    if last_l is not None:
                        mask &= half_mask(last_l, last_r, left, right)
                    if mask:
                        current.append((z, left, right, mask, path + (edge,)))
            ends[a, b, c] = current
            for z, _, _, mask, path in current:
                result[len(path)].append((z, c, mask, path))
    return result


def candidates(N, x, t, baseline):
    """One interval or two disjoint intervals with some common cut."""
    groups = chains(N, x, t)
    result = set()
    for a, first in groups.items():
        if a > baseline:
            result.update(tuple(sorted(path)) for _, _, _, path in first)
        for b, second in groups.items():
            if a + b <= baseline:
                continue
            ordered = sorted(second, reverse=True)
            for z, c, mask, path in first:
                for f, g, bits, other in ordered:
                    if c >= f:
                        break
                    if mask & bits and g // 2 + 1 < N + (z + 1) // 2:
                        result.add(tuple(sorted(path + other)))
    return result


def weights(rows, baseline):
    """Produce integer pair weights, then check every original inequality."""
    price = Counter()
    needs = {row: len(row) - baseline for row in rows}
    while needs:
        freq = Counter(p for row in needs for p in row)
        edge = max(freq, key=lambda k: (freq[k], k))
        price[edge] += 1
        needs = {
            row: amount - (edge in row)
            for row, amount in needs.items() if amount > int(edge in row)
        }
    for row in rows:
        check(len(set(row)) == len(row) <= baseline + sum(price[p] for p in row))
    return price


@cache
def verify_pairs():
    for (N, x), (r, budget, count) in LIMITS.items():
        totals = []
        found = 0
        for t in range(N):
            rows = candidates(N, x, t, r)
            found += len(rows)
            totals.append(sum(weights(rows, r).values()))
        check(found == count and max(totals) == budget)
        print("PASS two pseudoline intervals", N, x, r, max(totals), found)


@cache
def outside(n, m, N, x, tau):
    """Pay for oval pairs, mixed marks and pairs on the pseudoline."""
    s = N + x
    k = n - m
    T = (N * x - tau) // 2
    available = comb(N, 2) - T + tau
    options = list(middle60.options(N, x, 1))
    r, budget, _ = LIMITS.get((N, x), (x, 0, 0))
    best = (n - s) * (s // 2)
    for mixed, oval in product(range(9), repeat=2):
        peak = max(
            8 * (p + q) - q * oval - d * mixed - (8 * max(0, p - r) if q > d else 0)
            for p, q, d in options
        )
        spare = max(8 * (x // 2), (8 - oval) * (N // 2))
        price = k * peak + (m - s) * spare + oval * available + mixed * tau
        best = min(best, price // 8 + budget)
    return best


def splits(n, m, s):
    verify_pairs()
    k = n - m
    trivial = (n - s) * (s // 2)
    check(s >= 24 and sel.need(n, s, 0) > trivial)
    least = 1000
    for N in range((s + 1) // 2, s):
        if n == 65 and s == 46 and N >= 30:
            # These splits are kept in the class and price computation.
            continue
        x = s - N
        for tau in {sum((2 * i + j) % N < x for i in range(N)) for j in (0, 1)}:
            check((N * x - tau) % 2 == 0)
            T = (N * x - tau) // 2
            bound = (2 * N + 45) // 8
            if tracks68.closed(m, s, N, n) and any(
                (n - u) * (2 * u - n + 1) <= audit.defect(n) + 2 * k * bound
                for u in range(s, min(2 * N, m) + 1)
            ):
                goal = sel.need(n, s, T + comb(x, 2) // 3)
                check(goal > min(trivial, k * bound + (m - s) * (s // 2)))
            goal = sel.need(n, s, T)
            if goal > trivial:
                continue
            check(x >= 4)
            gap = goal - outside(n, m, N, x, tau)
            check(gap > 0, n, m, s, N, tau, gap)
            least = min(least, gap)
    return least


if __name__ == "__main__":
    for s, end in ((46, 48), (47, 52)):
        for m in range(s, end + 1):
            print("PASS split", m, s, splits(65, m, s))
