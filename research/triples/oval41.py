"""Necessary conditions for a split primary at 41 of 61. See oval41.md."""

from itertools import combinations
from math import comb

import audit_chords61
import deletion64
from audit_120 import check

LIMITS = {21: 68, 22: 70, 23: 72, 24: 72, 25: 72, 26: 72, 27: 65, 28: 52}


def bounds():
    for N, limit in LIMITS.items():
        x = 41 - N
        for e in range(2):
            rows = deletion64.split(N, x, e)
            tau = N * x - 2 * len(rows)
            for t in range(N):
                total = len(rows) + sum(
                    sum(r) % N == t for r in combinations(range(x), 3)
                )
                if total > 209:
                    continue
                marked = tau + sum(
                    (t - 2 * i) % N < x and (t - 3 * i) % N != 0 for i in range(x)
                )
                check(4 * (591 - total) + 3 - 2 * comb(20, 2) - 42 * N - marked >= 17)
            check(deletion64.surviving(41, rows, budget=8) >= limit)
            degrees = sorted(sum(k == N + i for _, _, k in rows) for i in range(x))
            for h in (3, 5, 7, 9):
                check(sum(max(0, d - 9 + h) for d in degrees[: x - h]) >= limit)
        print("PASS outside triples", N, limit)


def replay():
    for N, limit in LIMITS.items():
        x = 41 - N
        for e in range(2):
            rows = [
                (u, x + i, x + j)
                for u in range(x)
                for i in range(N)
                if i < (j := (e - i - u) % N)
            ]
            check(audit_chords61.deletion(rows, limit, set(range(41)), 8))
            for h in (3, 5, 7, 9):
                degree = [sum(z == i for z, _, _ in rows) for i in range(x)]
                lost = sum(sorted(degree, reverse=True)[:h])
                check(len(rows) - lost - (x - h) * (9 - h) >= limit)
            for t in range(N):
                tangent = 0
                triples = 0
                for i, j in combinations(range(x), 2):
                    k = (t - i - j) % N
                    tangent += k in (i, j)
                    triples += j < k < x
                y = 591 - len(rows) - triples
                if y < 382:
                    continue
                tangent += sum((e - 2 * i) % N < x for i in range(N))
                restored = 2 * N * 21 + 190 - 3 * y
                check(restored < 3 + y - 190 - tangent)
    check(
        [591 - 72 - (a * (61 - a) - 56) // 2 for a in range(26, 30)] == [92, 88, 85, 83]
    )
    print("PASS independent restored and surviving counts")


if __name__ == "__main__":
    bounds()
    replay()
