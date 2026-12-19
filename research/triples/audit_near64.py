"""Recompute the parity and exterior budgets by direct pair tests."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb

import numpy as np

import audit_exclusive68
import audit_population67
import audit_sums65
import audit_twopath65
import near64
import twopath65
from audit_120 import check


def order(m, u):
    return min(
        q for q in range(u, 200) for a in range(u, min(m, q) + 1)
        if (64 - a) * (2 * a - 63) <= 60 + 2 * (64 - m) * ((q + 45) // 8)
    )


def odd_cost(counts, n=64):
    return n - len(counts) + sum(max(1, 2 * len(counts) - n - 1 - 2 * z) for z in counts)


def verify_selections():
    tests = 0
    for m in (49, 50):
        H = order(m, 46)
        sums = Counter()
        for i, j, k in combinations(range(46), 3):
            for a in (i, j, k):
                sums[i + j + k, a] += 1
        for t in range(61):
            for q in range(H, 137):
                counts = [sum(sums[z, i] for z in range(t, 136, q)) for i in range(46)]
                check(odd_cost(counts) > 120)
        audit_sums65.replay(64, m, 46, 61)

    # Group signed completing ranks modulo q before taking the four lists.
    for t in range(63, 67):
        internal = sum(i + j + k == t for i, j, k in combinations(range(45), 3))
        holes = comb(45, 2) - 3 * internal
        need = max(holes - 50, (holes + 19 * (45 + 1 - 19) - 60 + 2) // 3)
        need -= sum(2 * i + j == t and i != j for i in range(45) for j in range(45))
        need -= audit_sums65.mark_price(45, t, 15, 0)
        sums = Counter(t - i - j for i, j in combinations(range(45), 2))
        for q in range(order(49, 45), 178):
            legal = Counter()
            for i, v in sums.items():
                if i % q >= 45:
                    legal[i % q] += v
            top = [v for _, v in legal.most_common(3)]
            check(sum(top) < need)
            candidates = [i for i, v in legal.items() if v + sum(top) >= need]
            choices = [
                list(range(45)) + list(row) for row in combinations(candidates, 4)
                if sum(legal[z] for z in row) >= need
            ]
            if not choices:
                continue
            # Look up the completing rank at every ordered pair.
            R = np.asarray(choices, dtype=np.int32)
            I, J = R[:, :, None], R[:, None, :]
            K = (t - I - J) % q
            allowed = np.zeros((len(R), q), dtype=bool)
            idx = np.arange(len(R))
            allowed[idx[:, None], R] = True
            triples = allowed[idx[:, None, None], K] & (I != J) & (I != K) & (J != K)
            degree = triples.sum(axis=2)
            check(np.all(15 + np.maximum(1, 33 - degree).sum(axis=1) > 120))
            tests += len(choices)
    check(tests == 33155)
    print("PASS direct pivot incidences at all four-spare extensions", tests)


def shifted(m, x, y, t, g, goal):
    lo, hi = min(g, 0), max(x - 1, g + y - 1)
    S = hi - lo
    used = set(range(x)) | set(range(g, g + y))
    check(S in (47, 48) and x + y == 48)
    total = t + g
    T = min(total - 3 * lo, 3 * hi - total)
    k = 64 - m
    cap = audit_sums65.mark_price(S + 1, T, k, 0)
    cap += sum(2 * i + j == total and i != j for i in used for j in used)
    H = order(m, 48)
    check(T > S and H > 3 * S - T)
    for q in range(H, 2 * S + 2):
        holes = {i % q for i in range(lo, hi + 1) if i not in used}
        occupied = {i % q for i in used}
        pairs = Counter((total - i - j) % q for i, j in combinations(used, 2))
        options = [i for i in pairs if i not in occupied]
        for r in range(m - 48 + 1):
            for chosen in combinations(options, r):
                check(cap + k * len(holes.difference(chosen))
                      + sum(pairs[h] for h in chosen) < goal)


def odd_pair(x, y, t, j):
    rows = audit_twopath65.incidence(x, y)
    debt = odd_cost([a + b for a, b in zip(rows[1, t], rows[3, j], strict=True)])
    # Bound one spare by all transformed weights spaced at least 83.
    # Here at most two different weights fit in their entire range.
    labels = [(0, i) for i in range(x)] + [(1, b) for b in range(y)]
    points = set(labels)
    possible = Counter()
    for (a, i), (b, h) in combinations(labels, 2):
        if (1 - a - b, t - i - h) in points or (3 - a - b, j - i - h) in points:
            continue
        possible[2 * (i + h) + (a + b) * (t - j), (a + b) % 2] += 1
    H = order(49, x + y)
    check(max(possible)[0] - min(possible)[0] < 2 * H)
    bound = max(possible.values())
    for (a, w), (b, z) in combinations(possible, 2):
        if abs(a - b) >= H:
            bound = max(bound, possible[a, w] + possible[b, z])
    check(debt + max(0, 32 - 2 * bound) > 120)


def verify():
    verify_selections()
    for m, limit in ((49, 486), (50, 504)):
        chosen = {
            (x, u - x, t) for u in range(48, m + 1) for x in range(8, u - 3)
            for t in audit_twopath65.costly(x, u - x, limit)
        }
        check(chosen == set(near64.large(m, limit)))
        counts = Counter()
        for x, y, t in chosen:
            for kind, q, g, keys, goal in twopath65.survivors(64, m, x, y, t):
                counts[kind] += 1
                if kind == "shift":
                    shifted(m, x, y, t, g, goal)
                else:
                    check(kind == "BBB" and m == 49 and x + y == 48)
                    odd_pair(x, y, t, next(j for p, j in keys if p == 3))
        check(counts == ({"shift": 50, "BBB": 10} if m == 49 else {"shift": 24}))
        upper = (4092 - 3 * m * (64 - m)) // 6
        check(audit_exclusive68.prices(m, 33, 175, limit, 181)[upper] == limit)
        price = limit + 15 + audit_population67.packing(64, m, [3, 15, 32, 57])
        check(price < 264 + 60 * F(96497, 21360))
        print("PASS hole allocation and ordered ordinary counts", m, counts, price)


if __name__ == "__main__":
    verify()
