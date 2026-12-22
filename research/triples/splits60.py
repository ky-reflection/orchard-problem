"""Integer chord budgets for full ovals plus one path. See lists60.md."""

import csv
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path

import arc65
import fan_labels_dense_audit as dense
import middle60
import oval_ends
import selection63 as sel
import tracks68
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")
OMIT = tuple((N, L - N) for L, last in ((42, 27), (43, 29))
             for N in range((L + 1) // 2, last + 1))


def tangencies(N, x):
    return {sum((2 * i + j) % N < x for i in range(N)) for j in (0, 1)}


def required():
    for N in range(23, 28):
        x = 42 - N
        for tau in tangencies(N, x):
            for h in range(7):
                debt = (x + h) * (2 * (42 + h) - 61 - N) + tau
                if 60 - x - h + max(x + h, debt) <= 108:
                    for t in range(N):
                        yield N, h, t, tau


def lists(N, x, t, base):
    chains = arc65.chains(N, x, t)
    for p, rows in chains.items():
        if p > base:
            for a, c, _, path in rows:
                yield a, c, path
        for r, other in chains.items():
            if p + r <= base:
                continue
            ordered = sorted(other, reverse=True)
            for a, c, mask, path in rows:
                for f, g, bits, suffix in ordered:
                    if c >= f:
                        break
                    if mask & bits and g // 2 + 1 < N + (a + 1) // 2:
                        yield a, g, path + suffix


@cache
def ends(N, x, p, q, d):
    return {(b, v) for (b, _), (v, _) in oval_ends.endpoints(N, x, p, q, d)}


@cache
def choices(N, x):
    return [(p, q, d) for p, q, d in middle60.options(N, x, 1)
            if not (p and q > d and q >= 2) or ends(N, x, p, q, d)]


@cache
def maxima(N, x, p, a, c):
    first, last = c // 2 + 1 - x, N + (a + 1) // 2 - 1 - x
    best = [0, 1, 2]
    for size, q, d in choices(N, x):
        if size != p or q <= best[d]:
            continue
        if q == 1:
            ok = first < N - x and last >= 0
        else:
            ok = any(first <= b and v <= last for b, v in ends(N, x, p, q, d))
        if ok:
            best[d] = q
    return tuple(best)


@cache
def inequalities(N, t, base, size=42):
    x = size - N
    rows = {(p, q, d, ()) for p, q, d in choices(N, x) if p <= base or q == d}
    indices = {e: i for i, e in enumerate(combinations(range(x), 2))}
    for a, c, path in lists(N, x, t, base):
        for d, q in enumerate(maxima(N, x, len(path), a, c)):
            if q > d:
                rows.add((len(path), q, d, tuple(indices[e] for e in path)))
    return rows


def prices():
    keys = set(required())
    count = tests = 0
    gap = 1000
    with TABLE.open(encoding="ascii") as stream:
        rows = csv.reader(stream)
        check(next(rows) == "N h residue tau base unit lambda oval mixed edges".split())
        for *data, values in rows:
            N, h, t, tau, base, unit, pay, oval, mixed = map(int, data)
            keys.remove((N, h, t, tau))
            x = 42 - N
            T = (N * x - tau) // 2
            fees = dict(tuple(map(int, e.split("="))) for e in values.split())
            check(unit > 0 and 0 <= oval <= unit and mixed >= 0 and base >= 0)
            check(all(0 <= i < comb(x, 2) and w > 0 for i, w in fees.items()))
            check(pay >= unit * (x // 2))
            for p, q, d, pairs in inequalities(N, t, base):
                q = min(q, N - x - h + d)
                check(unit * (p + q) <= pay + q * oval + d * mixed
                      + sum(fees.get(i, 0) for i in pairs))
                tests += 1
            total = (18 - h) * pay + oval * (comb(N, 2) - T + tau) + mixed * tau
            total += sum(fees.values()) + h * (N // 2) * (unit - oval)
            gap = min(gap, sel.need(60, 42, T) - Fraction(total, unit))
            count += 1
    check(not keys and gap > 0)
    print("PASS split prices", count, "rows", tests, "checks, margin", gap)


def verify():
    prices()
    for m in range(42, 49):
        for N, x in OMIT:
            L = N + x
            if L > m:
                continue
            check(not tracks68.closed(m, L, N, 60) or dense.lower_order(60, m, L) > 2 * N)
            if 23 <= N <= 27:
                continue
            for tau in tangencies(N, x):
                T = (N * x - tau) // 2
                check(arc65.outside(60, m, N, x, tau) < sel.need(60, L, T))
    print("PASS closed and short split tests", OMIT)


if __name__ == "__main__":
    verify()
