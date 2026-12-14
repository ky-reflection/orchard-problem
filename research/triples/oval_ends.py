"""Chord endpoint inventories for (n,m)=(71,51). See middle60.md."""

from functools import cache
from math import gcd
from itertools import product

import audit_segment
from audit_120 import check
import fan_labels_dense_audit as dense


@cache
def gaps(N, q):
    # For each primitive ratio allow zero, one or two gaps with
    # arbitrary positive integer scales. Retain the largest jump.
    states = {(0, 0, 0, 0)}
    cap = N - 3 * (q - 2)
    for a, b in product(range(1, cap + 1), repeat=2):
        cost = a + 2 * b
        if cost > cap or gcd(a, b) > 1:
            continue
        for _ in range(2):
            add = set()
            for i, s, v, jump in states:
                if i == q - 1:
                    continue
                for k in range(1, cap // cost + 1):
                    if v + k * cost + 3 * (q - 2 - i) <= N:
                        add.add((i + 1, s + k * a, v + k * cost, max(jump, k * a)))
            states.update(add)
    return [(s, v, jump) for i, s, v, jump in states if i == q - 1]


def endpoints(N, x, p, q, d):
    H = N - x
    check(p > 0 and q > d)
    for span, travel, jump in gaps(N, q):
        if span + 1 + max(2 * p, 3 * p - 6) > N:
            continue
        for left in range(-jump, H):
            right = H - 1 - span - left
            if not -jump <= right < H or (left < 0) + (right < 0) != d:
                continue
            for i in range(N - travel + 1):
                j = N - travel - i
                if (left < 0) == (i == 0) and (right < 0) == (j == 0):
                    yield (left, i), (H - 1 - right, j)


def exclude(options):
    omitted = set()
    for N in range(28, 32):
        x = 51 - N
        high = [(p, q, d) for p, q, d in options(N, x, 1) if p + q >= 16]
        check(high and all(p + q == 16 for p, q, d in high))
        totals = []
        for sigma in range(gcd(2, N)):
            # An endpoint of separation e and pseudoline index z
            # has oval indices u,u+e with 2u = sigma-z-e mod N.
            left, right, tangents = set(), set(), set()
            for p, q, d in high:
                for A, B in endpoints(N, x, p, q, d):
                    choices = []
                    for z, e in (A, B):
                        choices.append(
                            {
                                (z % N, u, (u + e) % N)
                                for u in range(N)
                                if (2 * u + z + e - sigma) % N == 0
                            }
                        )
                    if all(choices):
                        left.update(choices[0])
                        right.update(choices[1])
                        if d:
                            tangents.update(
                                t for c in choices for t in c if t[1] == t[2]
                            )
            extra = min(len(left), len(right))
            if all(d for p, q, d in high):
                extra = min(extra, len(tangents))
            totals.append(extra)
            missing = 51 * 50 // 2 - 3 * ((N * x - x + 1) // 2)
            check(missing + 20 * 32 - 67 > 3 * (20 * 15 + extra), N, sigma, extra)
        print("PASS oval", N, x, totals)
        omitted.add((N, x))
    return omitted


def central_sums(combined):
    def need(triples):
        missing = 1275 - 3 * triples
        return max(missing - 67, (missing + 640 - 67 + 2) // 3)

    sums = tuple(range(72, 79))
    counts = audit_segment.triples(51)
    H = dense.lower_order(71, 51, 51)
    for t in sums:
        for q in range(H, max(t, 150 - t) + 1):
            triples = sum(counts[i] for i in range(t % q, 151, q))
            check(need(triples) > 20 * ((q + 45) // 8), t, q)
        c, d = sorted((t - 50, 100 - t))
        check(need(counts[t]) > 26 + combined(c, d, 20), t)
    return sums
