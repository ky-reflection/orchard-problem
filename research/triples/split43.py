"""A full oval and one path at 43 of 62. See split43.md."""

import csv
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path

import arc65
import audit_arc65
import audit_lists60
import middle60
import selection63
import splits60
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")


def restoration():
    gap = 1000
    for N in range(22, 43):
        x = 43 - N
        paths = Counter((i + j + k) % N for i, j, k in combinations(range(x), 3))
        for e in (0, 1):
            mixed = sum((e - i - j) % N < x for i, j in combinations(range(N), 2))
            tau = sum((e - 2 * i) % N < x for i in range(N))
            check(tau <= x + 1 and 2 * mixed + tau == N * x)
            for t in range(N):
                pairs = sum(
                    (t - 2 * i) % N < x and (t - 3 * i) % N != 0 for i in range(x)
                )
                y = 611 - mixed - paths[t]
                chord = y - 171 - pairs - tau
                gap = min(gap, 3 + chord + 3 * y - 40 * N - 171)
            if 24 <= N <= 29:
                continue
            need = selection63.need(62, 43, mixed)
            if need <= 399:
                check(arc65.outside(62, 43, N, x, tau) < need)
    check(gap > 0)
    print("PASS restored grids and short splits", gap, flush=True)


def weighted():
    todo = {
        (N, t, tau)
        for N in range(24, 30)
        for t in range(N)
        for tau in splits60.tangencies(N, 43 - N)
    }
    least = 1000
    count = 0
    with TABLE.open(encoding="ascii") as stream:
        for row in list(csv.reader(stream))[1:]:
            N, t, tau, base, unit, pay, oval, mixed = map(int, row[:-1])
            todo.remove((N, t, tau))
            x = 43 - N
            fees = dict(tuple(map(int, e.split("="))) for e in row[-1].split())
            check(
                unit > 0
                and 0 <= oval <= (2 if N == 29 else 1) * unit
                and mixed >= 0
                and pay >= 0
                and 0 <= base <= x // 2
            )
            check(all(0 <= i < comb(x, 2) and w > 0 for i, w in fees.items()))
            for p, q, d, edges in splits60.inequalities(N, t, base, 43):
                q = min(q, N - x + d)
                amount = 2 * (p + q)
                if N != 29:
                    amount -= max(p + q - 12, 0)
                check(
                    unit * amount
                    <= pay + oval * q + mixed * d + sum(fees.get(i, 0) for i in edges)
                )
                count += 1
            T = (N * x - tau) // 2
            cost = (
                19 * pay
                + oval * (comb(N, 2) - T + tau)
                + mixed * tau
                + sum(fees.values())
            )
            goal = selection63.need(62, 43, T) if N == 29 else 440 - T
            least = min(least, goal - Fraction(cost, 2 * unit))
    check(not todo and least > 0)
    print("PASS discounted chords", count, least, flush=True)


def reverse():
    # Cut at every available pseudoline completion and keep all oval counts.
    tests = 0
    with TABLE.open(encoding="ascii") as stream:
        for row in list(csv.reader(stream))[1:]:
            N, t, tau, base, unit, pay, oval, mixed = map(int, row[:-1])
            x = 43 - N
            fees = dict(tuple(map(int, e.split("="))) for e in row[-1].split())
            fee = {
                pair: fees.get(i, 0) for i, pair in enumerate(combinations(range(x), 2))
            }

            def compare(p, q, d, bill):
                value = unit * (
                    2 * (p + q) if N == 29 else min(2 * p + 2 * q, p + q + 12)
                )
                check(value - oval * q - mixed * d - bill <= pay)

            for p, q, d in middle60.options(N, x, 1):
                if q > d + N - x or p > base and q > d:
                    continue
                if p and q > d and q >= 2 and not audit_lists60.ends(N, x, p, q, d):
                    continue
                compare(p, q, d, 0)
            seen = set()
            for cut in range(x, N):
                for path in audit_arc65.paths(N, x, t, cut, base):
                    lifts = [cut - N + (t - i - j - cut) % N for i, j in path]
                    lo = max(max(lifts), max(j for i, j in path)) + 1
                    hi = min(min(lifts) + 1, min(i for i, j in path)) + N - 1
                    if (path, lo, hi) in seen:
                        continue
                    seen.add((path, lo, hi))
                    bill = sum(fee[e] for e in path)
                    for q, d in audit_lists60.viable(N, x, len(path), lo, hi):
                        if q - d <= N - x:
                            compare(len(path), q, d, bill)
            tests += len(seen)
            T = (N * x - tau) // 2
            cost = (
                19 * pay
                + sum(fee.values())
                + mixed * tau
                + oval * (comb(N, 2) + tau - T)
            )
            goal = comb(43, 2) - 3 * T - 58 + 10 if N == 29 else 611 - 171 - T
            check(cost < 2 * unit * goal)
    print("PASS explicit cuts at 43", tests)


if __name__ == "__main__":
    restoration()
    weighted()
    reverse()
