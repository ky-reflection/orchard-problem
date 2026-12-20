"""Pencils on two paths with an AAB sum and a BBB sum. See pencils62.md."""

import csv
from bisect import bisect_left
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path

import selection63 as sel
from audit_120 import check


TABLE = Path(__file__).with_suffix(".csv")
# Repeated length x, AAB sum t -> range of BBB sums and largest population.
CASES = {
    (27, 33): (25, 33, 46),
    (27, 34): (23, 33, 47),
    (27, 35): (22, 32, 47),
    (28, 34): (26, 27, 48),
    (28, 35): (23, 29, 48),
}
REMOVE = {
    (27, 33): {57, 58, 79, 83, 150},
    (27, 34): {99, 183, 193},
    (27, 35): {161, 171, 187, 190, 196},
    (28, 34): {66, 221},
    (28, 35): set(),
}


@cache
def counts(x, t, j):
    y = 46 - x
    mixed = sum(0 <= t - i - h < y for i, h in combinations(range(x), 2))
    pure = sum(sum(r) == j for r in combinations(range(y), 3))
    ta = sum(0 <= t - 2 * i < y for i in range(x))
    tb = sum(0 <= j - 2 * i < y and j != 3 * i for i in range(y))
    return sel.need(62, 46, mixed + pure), mixed, pure, ta, tb


def pairs(x, t):
    y = 46 - x
    for i in range(x):
        for h in range(i + 1, x):
            if not 0 <= t - i - h < y:
                yield i, h
        for k in range(y):
            h = t - i - k
            if not 0 <= h < x:
                yield i, h


def oval(x, t, N):
    # The circumference is N/2. Each ordered pair uses its own lift.
    edges = set()
    for k, (a, b) in enumerate(pairs(x, t)):
        if k in REMOVE[x, t]:
            continue
        for i, h in ((a, b), (b, a)):
            left = 2 * i % N
            right = left + (2 * h - left) % N
            check(left < right)
            edges.add((left, right))
            edges.add((left + N, right + N))
    # Nested pairs, second endpoint travels farther.
    nested = []
    best = 0
    for a, b in sorted(edges):
        score = (
            max([0] + [v for left, r, v in nested if left < a and r - b > a - left]) + 1
        )
        nested.append((a, b, score))
        best = max(best, score)
    # Crossing pairs, longest increasing subsequence after fixing one chord.
    ordered = sorted(edges, key=lambda p: (p[0], -p[1]))
    for a, b in ordered:
        if a >= N:
            break
        tails = []
        for i, h in ordered:
            if a < i < b < h < a + N:
                u = bisect_left(tails, h)
                if u == len(tails):
                    tails.append(h)
                else:
                    tails[u] = h
        best = max(best, 1 + len(tails))
    return best


def separated():
    for (x, t), (first, last, top) in CASES.items():
        y = 46 - x
        cost = max(oval(x, t, N) for N in range(2 * x - 1, 4 * x + 1, 2))
        for q in range(35, 2 * x + 1):
            for sums, size in (
                ((i + h for i, h in combinations(range(x), 2)), y),
                ((i + k for i in range(x) for k in range(y)), x),
            ):
                levels = Counter((t - z) % q for z in sums if (t - z) % q >= size)
                check(max(levels.values(), default=0) <= 11)
        for j in range(first, last + 1):
            goal, _, p, ta, _ = counts(x, t, j)
            for m in range(46, top + 1):
                price = cost * (62 - m) + 11 * (m - 46) + ta + len(REMOVE[x, t])
                check(price + comb(y, 2) - 3 * p < goal, x, t, j, m, price, cost)
        print("PASS separated", x, t, cost, flush=True)


def marks(x, t, j, N):
    # Units of 1/4 step, period N/2. Group all rotations by literal sum.
    period = 2 * N
    offset = N + 2 * (t - j)
    ranks = list(range(0, 4 * x, 4)) + [offset + 4 * i for i in range(46 - x)]
    used = set(ranks)
    for a, b in combinations(ranks, 2):
        c = (4 * t + offset - a - b) % period
        if c not in used:
            yield tuple(sorted((a, b, c)))


def arcs(period, entries, fees):
    groups = defaultdict(list)
    for i, (a, b, c) in enumerate(entries):
        v = 1000 - fees.get(i, 0)
        if v:
            for _ in range(3):
                groups[a + b + c].append((a, b, c, v))
                # The left slot can cross the cut inside one trace.
                if c < period:
                    groups[a + b + c + 3 * period].append(
                        (a + period, b + period, c + period, v)
                    )
                a, b, c = b, c, a + period
    scores = defaultdict(Counter)
    for rows in groups.values():
        prev = []
        for a, b, c, v in sorted(rows):
            start = {a: v} if a < period else {}
            for left, h, r, prices in prev:
                if left < a and b < h and r < c:
                    for z, w in prices.items():
                        if c < z + period and w + v > start.get(z, 0):
                            start[z] = w + v
            prev.append((a, b, c, start))
            for z, w in start.items():
                scores[z][c] = max(scores[z][c], w)

    # Fix the first span and concatenate at most two further disjoint spans.
    @cache
    def tail(begin, end, n):
        best = 0
        for a, ends in scores.items():
            if begin < a < end:
                for b, v in ends.items():
                    if b < end:
                        best = max(best, v + (tail(b, end, 1) if n == 2 else 0))
        return best

    return max(
        v + tail(c, a + period, 2) for a, row in scores.items() for c, v in row.items()
    )


def compact():
    jobs = set()
    for (x, t), (first, last, _) in CASES.items():
        for j in range(first, last + 1):
            A = [t - 44, t]
            B = [min(t - 2 * x + 3, j - 2 * (46 - x) + 3), max(t - 1, j - 1)]
            check(A[1] - A[0] <= 44 and B[1] - B[0] < 88)
            check(max(abs(2 * (a - b) - t + j) for a in A for b in B) < 110)
            for N in range(89, 221, 2):
                if 4 * (x - 1) < N + 2 * (t - j) and 4 * (45 - x) < N - 2 * (t - j):
                    jobs.add((x, t, j, N))
    count = len(jobs)
    least = 100000
    with TABLE.open(encoding="ascii") as stream:
        for x, t, j, ns, line in list(csv.reader(stream))[1:]:
            x, t, j = map(int, (x, t, j))
            goal, mixed, pure, ta, tb = counts(x, t, j)
            fees = dict(tuple(map(int, s.split("="))) for s in line.split())
            for N in map(int, ns.split()):
                jobs.remove((x, t, j, N))
                entries = list(marks(x, t, j, N))
                check(len(entries) == comb(46, 2) - 3 * (mixed + pure) - ta - tb)
                check(
                    all(
                        0 <= i < len(entries) and 0 < v <= 1000 for i, v in fees.items()
                    )
                )
                cost = arcs(2 * N, entries, fees)
                for m in range(46, CASES[x, t][2] + 1):
                    gap = (
                        1000 * (goal - ta - tb - 23 * (m - 46))
                        - sum(fees.values())
                        - (62 - m) * cost
                    )
                    check(gap > 0, x, t, j, N, m, cost, gap)
                    least = min(least, gap)
    check(not jobs, len(jobs))
    print("PASS same component", count, least, flush=True)


if __name__ == "__main__":
    separated()
    compact()
