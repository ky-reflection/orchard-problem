"""Replay the split comparisons from reflected domains and keep/delete choices."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb

import audit_pivots62 as alt
import audit_turn61
import companions61 as small
import intersections61 as big
from audit_120 import check


class Audit(audit_turn61.Audit):
    filename = "intersections61.csv"
    columns = [(F(103, 2), 12)]


def primary():
    for kind, b, data in alt.domains(41):
        if kind != "split" or 41 - b not in big.CAP:
            continue
        N = 41 - b
        for B, w in alt.outer64.corners(data, 100):
            for v in range(len(B), 99, -1):
                lower = 24 * v - 51 * (w - 9) - 168
                upper = 48 * v - 103 * (w - 9) - 336
                if lower + 34 <= small.PRIMARY[N] and upper + 96 <= big.CAP[N][0]:
                    break
                for subset in combinations(B, v):
                    degrees = Counter()
                    for a, z in combinations(subset, 2):
                        if sum(abs(i - j) for i, j in zip(a, z)) == 2:
                            degrees[a] += 1
                            degrees[z] += 1
                    width = 3 * v - sum(degrees.values()) // 2
                    p = {r for cell in subset if degrees[cell] == 5 for r in data[cell]}
                    count = min(2, len(p))
                    check(
                        24 * v - 51 * (width - 9) - 168 + 17 * count <= small.PRIMARY[N]
                    )
                    check(
                        48 * v - 103 * (width - 9) - 336 + 48 * count <= big.CAP[N][0]
                    )
        for v in range(21, 100):
            check(
                48 * v - 103 * (small.c.tiers61.width(v) - 9) - 336 + 96
                <= big.CAP[N][0]
            )
            check(
                24 * v - 51 * (small.c.tiers61.width(v) - 9) - 168 + 34
                <= small.PRIMARY[N]
            )
    print("PASS reflected primary projections")


def subsets(m, rows, k, cutoff):
    def walk(remaining, free, H):
        left = k - len(H)
        if not left:
            if len(remaining) <= cutoff:
                yield H
            return
        if left > len(free):
            return
        deg = Counter(i for row in remaining for i in row if i in free)
        high = deg.most_common(left)
        if len(remaining) - sum(v for i, v in high) > cutoff:
            return
        if not high:
            for rest in combinations(free, left):
                yield H.union(rest)
            return
        i = high[0][0]
        yield from walk(remaining, free - {i}, H)
        yield from walk([u for u in remaining if i not in u], free - {i}, H | {i})

    yield from walk(rows, set(range(m)), set())


def check_hits(m, rows, k, L):
    rechecked = {tuple(sorted(H)) for H in subsets(m, rows, k, L)}
    check(rechecked == {tuple(sorted(H)) for H in small.hits(rows, m, L, k)})
    return rechecked


def costs():
    for N in big.CAP:
        x = 41 - N
        for k, h in [(8, 0), (8, 1), (9, 3)]:
            worst = -1000
            for e in (0, 1):
                masks = [
                    sum(1 << j for j in range(i) if (e - i - j) % N < x)
                    for i in range(N)
                ]
                tangent = sum(1 << i for i in range(N) if (e - 2 * i) % N < x)

                def loss(mask, high, left, limit):
                    if not left:
                        return 0
                    answer = limit
                    for i in range(left - 1, high):
                        more = 2 * ((tangent >> i) & 1)
                        # Higher ranks already selected.
                        more += sum(
                            (masks[j] >> i) & 1
                            for j in range(i + 1, N)
                            if mask >> j & 1
                        )
                        if more < answer:
                            answer = min(
                                answer,
                                more
                                + loss(mask | (1 << i), i, left - 1, answer - more),
                            )
                    return answer

                minimum = loss(0, N, k - h, 100)
                base = (
                    419
                    - k * (21 - k)
                    - comb(k, 2)
                    - 2 * sum(v.bit_count() for v in masks)
                )
                worst = max(
                    worst, base + 2 * x * (k - h) + N * h - h * (k - h) - minimum
                )
            check(worst == big.budget(N, k, h))
    print("PASS independent common oval budgets")


def exclusions():
    check_hits(22, [u for u in combinations(range(22), 3) if sum(u) % 22 == 0], 9, 9)
    for t in (32, 33):
        check_hits(23, [u for u in combinations(range(23), 3) if sum(u) == t], 9, 2)
    for e in (0, 1):
        check_hits(
            23,
            [
                (i, j, 15 + (e - i - j) % 15)
                for i, j in combinations(range(15), 2)
                if (e - i - j) % 15 < 8
            ],
            9,
            2,
        )
    tests = 0
    for m in range(27, 30):
        for kind, key, pts, rows in big.models(m):
            if len(rows) > big.nominal(m) or len(pts) < 30:
                continue
            for n, (_, cap, L) in big.CAP.items():
                if big.possible(n, m, rows):
                    break
                for k in range(m - 20, 10):
                    for chosen in check_hits(m, rows, k, L):
                        H = set(chosen)
                        cost = sum(min(2, len(set(r) - H)) for r in rows)
                        complete = [set(r) for r in rows if H.issuperset(r)]
                        pairs = [
                            set(r) & H for r in rows if len(H.intersection(r)) == 2
                        ]
                        for h in (3, 5, 7, 9) if k == 9 else range(k + 1):
                            limit = big.budget(n, k, h)
                            if cost > limit:
                                continue
                            for Q in combinations(H, k - h):
                                if any(len(r.intersection(Q)) != 2 for r in complete):
                                    continue
                                demand = [
                                    sum(i in r and not r.issubset(Q) for r in pairs)
                                    for i in Q
                                ]
                                if max(demand, default=0) > 1:
                                    continue
                                check(
                                    not (k == 8 and h < 2 or k == 9 and h == 3)
                                    and cost + sum(demand) > limit
                                )
                tests += 1
    print("PASS reversed deletions and common-point charges", tests)


if __name__ == "__main__":
    audit_turn61.side.main(rim=True, corner=Audit())
    primary()
    costs()
    exclusions()
