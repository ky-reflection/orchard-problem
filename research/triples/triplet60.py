"""The three largest profitable classes at 60 and 62."""

from itertools import combinations, combinations_with_replacement

import audit72
import fan_labels_dense_audit as dense
import triplet65
import twopath65
from audit_120 import check


def occupied(v, seats):
    if v >= 44:
        check(seats >= 23)
    if v >= 70:
        check(seats >= 28)


def circles(n=60, m=48, total=202):
    for N in range(4, m + 1):
        check(min(N - 2, m - N - 2) < 23)
        if N >= 8:
            for x in range(4, min(N, m - N) + 1):
                occupied(dense.split(N, x), N + x - 2)
            for x, y, z in combinations_with_replacement(range(4, N + 1), 3):
                if x + y + z <= m - N and dense.split(N, x) >= 44:
                    check(sum(dense.split(N, a) for a in (x, y, z)) < total)
        lone = dense.nominal(N) if N <= audit72.path.circle(n) else 0
        for P in triplet65.parts(m - N, N):
            if sum(x - 1 for x in P) >= N:
                continue
            offers = [((), lone)]
            for i, x in enumerate(P):
                offers.append(((i,), dense.repeat(x)))
                for j in range(i):
                    offers.append(((j, i), (x - 2) * (P[j] - 2)))
            large = [(A, v) for A, v in offers if v >= 44]
            for A, v in large:
                occupied(v, N + sum(P[i] - 2 for i in A))
            for rows in combinations(large, 3):
                if sum(v for _, v in rows) >= total:
                    check(any(not A for A, _ in rows))
                    check(any(len(A) == 1 and dense.lower_order(n, m, N + P[A[0]]) > 2 * N
                              for A, _ in rows))


def paths(n=60, m=48, pair=140, total=202, expected=274):
    for P in triplet65.parts(m, m):
        if len(P) <= 3:
            for A, _, v in triplet65.paths(P, 44, 23):
                occupied(v, sum(P[i] - 2 for i in set(A)))
    count = 0
    for P, a, b, c in triplet65.path_triples(n, m, 44, 23, pair, total):
        check(len(P) == 2)
        sums = {sum(A): t for A, t, _ in (a, b, c)}
        check(set(sums) == {0, 1, 2})
        for row in twopath65.survivors(n, m, *P, sums[1], (0, sums[0])):
            check((2, sums[2]) not in row[3])
        count += 1
    check(count == expected)
    print("PASS triples of classes", count)


def verify(profile):
    check((profile.m, profile.budget, profile.limit, profile.target) == (48, 311, 408, 408))
    check(profile.best(153, 311, True) <= 408)
    count = 0
    for v in range(24, 154):
        for w in range(24, min(v, 159 - v) + 1):
            room = 311 - v - w - profile.j[v] - profile.j[w] - 6
            if room < 0:
                continue
            top = 6 * (v + w) - profile.fee(v, 408) - profile.fee(w, 408)
            if top + profile.best(w, room, False) <= 408:
                continue
            check(v + w >= 140)
            tail = max(43, 201 - v - w)
            check(top + profile.best(min(tail, w), room, False) <= 408)
            count += 1
    print("PASS three required classes", count)
    circles()
    paths()
