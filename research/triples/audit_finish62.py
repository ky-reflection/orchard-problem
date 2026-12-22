"""Reverse checks for the three-path and partition tests in finish62.md."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from math import isqrt

import classes62
import fan_labels_dense_audit as dense
import triplet65
from audit_120 import check


def forward():
    # Exact size in a class, then upper bounds for each available capacity.
    value = [-(10**6)] * 161
    value[0] = 0
    tail = [[0] * 322 for _ in range(21)]
    for v in range(21, 161):
        j = max(18 if v == 21 else 0, isqrt(12 * v - 4) + 1)
        pay = 96 * (v - 7) - 205 * (j - 9)
        for size in range(v, 161):
            value[size] = max(value[size], pay + value[size - v])
        check(value[v] == classes62.pay(v))
        cost = v + isqrt(12 * v - 4) + 4
        row = tail[-1].copy()
        for r in range(cost, 322):
            row[r] = max(row[r], row[r - cost] + value[v])
        tail.append(row)
    for v in range(21, 161):
        for r in range(322):
            check(tail[v][r] == classes62.best(v, r))
    print("PASS forward class partitions")


def determinant():
    counts = Counter()
    for P, *rows in triplet65.path_triples(62, 49, 44, 23, 156, 212):
        check(len(P) == 2)
        abc = {sum(A): t for A, t, _ in rows}
        check(set(abc) == {0, 1, 2})
        delta = abs(abc[0] - 2 * abc[1] + abc[2])
        check(0 < delta < dense.lower_order(62, 49, sum(P)) == 91)
        counts[delta] += 1
    check(counts == {48: 2, 49: 86, 50: 128, 51: 102, 52: 32})
    print("PASS two-path determinants", sorted(counts.items()))


def degrees(P, t):
    points = [(a, i) for a, size in enumerate(P) for i in range(size)]
    table = defaultdict(lambda: [0] * 49)
    for triple in combinations(range(49), 3):
        labels, ranks = zip(*(points[i] for i in triple))
        for i in triple:
            table[labels, sum(ranks)][i] += 2

    @cache
    def debt(keys, stop=49):
        return (
            62
            - stop
            + sum(
                max(1, 35 - sum(col))
                for col in zip(*(table[key][:stop] for key in keys))
            )
        )

    mixed = ((0, 1, 2), t)
    a, b, c = P
    low = 1000
    types = list(combinations_with_replacement(range(3), 3))
    for g in range(a, 29):
        # C in a different coset. Test possible doubles of A and B
        # by reducing actual integer ranks in the two cosets.
        for q in range(g + b, 101):
            keys = tuple(
                (A, i)
                for A, i in table
                if A.count(2) == 1 and (i + A.count(1) * g - g - t) % q == 0
            )
            check(mixed in keys)
            low = min(low, debt(keys, 49 if q < 46 else a + b))

        # All in one coset. Use the actual three origins, with
        # different cutoffs on the smaller gap and the difference.
        for h in range(b, 151):
            for k in range(max(c, 91 - g - h), 151):
                if min(h, k) > 100 or abs(h - k) > 50:
                    continue
                q = g + h + k
                origins = (0, g, g + h)
                total = sum(origins) + t
                keys = []
                for i, j, z in types:
                    r = (total - origins[i] - origins[j] - origins[z]) % q
                    if ((i, j, z), r) in table:
                        keys.append(((i, j, z), r))
                check(mixed in keys)
                low = min(low, debt(tuple(keys)))
    check(low > 116, P, t, low)
    print("PASS aligned and partial ABC", P, t, low)


if __name__ == "__main__":
    forward()
    determinant()
    for lengths, t in (((15, 17, 17), 23), ((16, 16, 17), 22), ((16, 16, 17), 23)):
        for P in sorted(set(permutations(lengths))):
            degrees(P, t)
