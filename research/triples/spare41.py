"""A 41-point split and one further smooth original at 61. See spare41.md."""

import csv
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path

import middle60
import ovalchords61 as oval
import splits60
from audit_120 import check


def verify():
    check(all(p + q <= 10 for p, q, d in splits60.choices(21, 20)))
    check(19 * 10 + 10 < 401 - 200)
    for N in range(21, 29):
        x = 41 - N
        upper = (N * x - min(splits60.tangencies(N, x))) // 2
        upper += max(Counter(sum(r) % N for r in combinations(range(x), 3)).values())
        check(4 * (591 - min(220, upper + 20)) + 3 - 42 - 342 > 40 * N)
    gaps = []

    def price(N, t, tau, unit, pay, b, c, fees, extra):
        u = ((41 - N) * N - tau) // 2
        cap = {22: -1, 23: -1, 24: 2, 25: 7, 26: 9}[N]
        total = 19 * pay + (comb(N, 2) - u + tau) * b + tau * c + sum(fees.values())
        gap = 401 - u + 2 * (cap + 1) - Fraction(total + extra, unit)
        check(gap > 0, N, t, tau, gap)
        gaps.append(gap)

    def costs(N, field, unit):
        f = dict(tuple(map(int, z.split("="))) for z in field.split())
        x = 41 - N
        check(all(0 <= i < comb(x, 2) and v > 0 for i, v in f.items()))
        fee = {e: f.get(i, 0) for i, e in enumerate(combinations(range(x), 2))}
        loads = Counter()
        for (i, j), a in fee.items():
            loads[(i + j) % N] += max(0, unit - a)
        return fee, max(loads.values())

    # The original rows are checked in both directions by ovalchords61.
    todo = set()
    with oval.TABLE.open(encoding="ascii") as stream:
        for row in list(csv.reader(stream))[1:]:
            N, t, tau, _, unit, pay, b, c = map(int, row[:-1])
            fee, charge = costs(N, row[-1], unit)
            price(N, t, tau, unit, pay, b, c, fee, (unit - b) * (N // 2))
            if N in (24, 25):
                todo.add((N, t, tau))
            else:
                price(N, t, tau, unit, pay, b, c, fee, charge)
    with Path(__file__).with_suffix(".csv").open(encoding="ascii") as stream:
        for row in list(csv.reader(stream))[1:]:
            N, t, tau, base, mask, unit, pay, b, c, spare = map(int, row[:-1])
            todo.remove((N, t, tau))
            check(mask == 3 and 0 <= base <= 6 and unit > 0 and min(pay, b, c) >= 0)
            x = 41 - N
            fee, charge = costs(N, row[-1], unit)
            check(charge <= spare)

            def compare(p, q, d, bill):
                check(unit * (p + q) <= pay + q * b + d * c + bill, N, t, p, q, d)

            for p, q, d in middle60.options(N, x, 1):
                if q == d and p <= 6:
                    compare(p, q, d, 0)
            oval.replay(N, x, t, base, fee, compare)
            price(N, t, tau, unit, pay, b, c, fee, spare)
    check(not todo)
    print("PASS split of 41 with spare", len(gaps), min(gaps))


if __name__ == "__main__":
    verify()
