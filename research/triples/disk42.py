"""Full splits at 42 of 61. Check prices by all cuts and endpoint separations."""

import csv
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, gcd
from pathlib import Path

import audit_arc65
import audit_lists60
import middle60
import oval_ends
import selection63
import splits60
from audit_120 import check


def zero(N, x, d):
    return max((N + 1 + d) // 3, (N - x + 1) // 2 if not d else 0)


def required():
    jobs = set()
    check(selection63.need(61, 42, 0) > 399)
    for N in range(21, 43):
        x = 42 - N
        top = (N * x - min(splits60.tangencies(N, x))) // 2
        top += max(Counter(sum(r) % N for r in combinations(range(x), 3)).values(), default=0)
        check(4 * (591 - min(220, top)) + 3 - 42 - 2 * comb(19, 2) > 40 * N)
        if 23 <= N <= 28:
            jobs.update((N, t, s, h) for t in range(N) for s in range(gcd(2, N)) for h in (1, 2))
            continue
        for tau in splits60.tangencies(N, x):
            B = selection63.need(61, 42, (N * x - tau) // 2)
            if B > 399:
                continue
            for p, q, d in splits60.choices(N, x):
                if p or q <= zero(N, x, d):
                    check(19 * (p + q) < B, N, p, q, d, B)
    return jobs


@cache
def endpoints(N, x, p, q, d, sigma):
    parity = gcd(2, N)
    result = set()
    for (a, i), (b, j) in oval_ends.endpoints(N, x, p, q, d):
        if (sigma - x - a - i) % parity or (sigma - x - b - j) % parity:
            continue
        if N == 25 and q == 7:
            check((not i and -3 <= a < 0) or (not j and 8 <= b <= 10))
        result.add((x + a, x + b))
    other = set()
    for span, travel, jump in audit_lists60.travel(N, q):
        if N - span <= max(2 * p, 3 * p - 6):
            continue
        for a in range(x - jump, N):
            b = a + span
            if b < x or b >= N + jump or (a < x) + (b >= N) != d:
                continue
            for i in range(N - travel + 1):
                j = N - travel - i
                if (i == 0) != (a < x) or (j == 0) != (b >= N):
                    continue
                if (a + i - sigma) % parity == (b + j - sigma) % parity == 0:
                    other.add((a, b))
    check(other == result)
    return result


@cache
def options(N, p, lo, hi, sigma):
    x = 42 - N
    pairs = set()
    for r, q, d in middle60.options(N, x, 1):
        if r != p or q <= d:
            continue
        if q == 1:
            if max(x, lo) <= min(N - 1, hi):
                pairs.add((q, d))
        elif any(lo <= a and b <= hi for a, b in endpoints(N, x, p, q, d, sigma)):
            pairs.add((q, d))
    return pairs


def verify():
    jobs = required()
    gaps = []
    tests = 0
    with Path(__file__).with_suffix(".csv").open(encoding="ascii") as f:
        for row in list(csv.reader(f))[1:]:
            N, t, sigma, base, halves, unit, pay, oval, mixed, seven = map(int, row[:-1])
            check(halves in (1, 2, 3) and base >= 0 and unit > 0)
            for h in (1, 2):
                if h & halves:
                    jobs.remove((N, t, sigma, h))
            x = 42 - N
            tau = sum((sigma - 2 * i) % N < x for i in range(N))
            T = (N * x - tau) // 2
            check(min(pay, oval, mixed, seven) >= 0 and (not seven or N == 25))
            costs = dict(tuple(map(int, z.split("="))) for z in row[-1].split())
            check(all(0 <= i < comb(x, 2) and v > 0 for i, v in costs.items()))
            fees = {e: costs.get(i, 0) for i, e in enumerate(combinations(range(x), 2))}

            def compare(p, q, d, bill):
                nonlocal tests
                extra = seven if p and q == 7 else 0
                check(unit * (p + q) <= pay + q * oval + d * mixed + extra + bill,
                      N, t, sigma, p, q, d, bill)
                tests += 1

            for p, q, d in splits60.choices(N, x):
                if not p and q > zero(N, x, d):
                    continue
                if p and q > d and (p > base or (q, d) not in options(N, p, 1 - N, 2 * N, sigma)):
                    continue
                compare(p, q, d, 0)

            seen = set()
            for cut in range(x, N):
                for path in audit_arc65.paths(N, x, t, cut, base, halves):
                    lifts = [cut - N + (t - i - j - cut) % N for i, j in path]
                    lo = max(max(lifts), max(j for i, j in path)) + 1
                    hi = min(min(lifts) + 1, min(i for i, j in path)) + N - 1
                    if (path, lo, hi) in seen:
                        continue
                    seen.add((path, lo, hi))
                    bill = sum(fees[e] for e in path)
                    for q, d in options(N, len(path), lo, hi, sigma):
                        compare(len(path), q, d, bill)
            total = 19 * pay + oval * (comb(N, 2) - T + tau) + mixed * tau
            total += 6 * seven + sum(costs.values())
            gaps.append(selection63.need(61, 42, T) - Fraction(total, unit))
    check(not jobs and min(gaps) > 0)
    print("PASS full splits at 42", len(gaps), tests, min(gaps))


if __name__ == "__main__":
    verify()
