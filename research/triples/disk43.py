"""Excluding a full oval and 43-N pseudoline positions at 61. See window43.md."""

import csv
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path

import arc65
import audit_lists60
import disk42
import middle60
import ovals62
import selection63 as sel
import splits60
import window43
from audit_120 import check


def required():
    jobs = set()
    margins = []
    for N in range(22, 43):
        x = 43 - N
        tau = splits60.tangencies(N, x)
        path = Counter(sum(r) % N for r in combinations(range(x), 3))
        upper = (N * x - min(tau)) // 2 + max(path.values(), default=0)
        for u in range(43, min(2 * N, 49) + 1):
            T = min(upper, sel.audit.K(61, u) // 6)
            margins.append(window43.restoration(u, 2 * N, T))
            upper += u // 2
        if 24 <= N <= 29:
            for h in range(min(N - x, 6) + 1):
                if (x + h) * (24 + 2 * h - N) + min(tau) <= 114:
                    jobs.update((N, h, t, a) for a in tau for t in range(N))
            continue
        for a in tau:
            goal = sel.need(61, 43, (N * x - a) // 2)
            if goal <= 378:
                for m in range(43, 50):
                    check(arc65.outside(61, m, N, x, a) < goal)
    check(min(margins) > 0 and sel.need(61, 43, 0) > 378)
    print("PASS 43-point split restoration", min(margins), flush=True)
    return jobs


def verify():
    todo = required()
    gaps = []
    tests = 0
    last = None
    with Path(__file__).with_suffix(".csv").open(encoding="ascii") as f:
        for row in list(csv.reader(f))[1:]:
            N, h, t, tau, base, U, pay, oval, mixed = map(int, row[:-1])
            todo.remove((N, h, t, tau))
            if last != N:
                last = N
                splits60.inequalities.cache_clear()
                ovals62.replay.cache_clear()
            x = 43 - N
            check(U > 0 and 0 <= oval <= U and mixed >= 0 and 0 <= base <= x // 2)
            check(pay >= U * (x // 2))
            fees = dict(tuple(map(int, z.split("="))) for z in row[-1].split())
            check(all(0 <= i < comb(x, 2) and value > 0 for i, value in fees.items()))

            for p, q, d, edges in splits60.inequalities(N, t, base, 43):
                q = min(q, N - x - h + d)
                if p == 0:
                    q = min(q, disk42.zero(N, x, d))
                check(U * (p + q) <= pay + oval * q + mixed * d + sum(fees.get(i, 0) for i in edges))

            def compare(p, q, d, bill):
                nonlocal tests
                if q - d <= N - x - h and (p or q <= disk42.zero(N, x, d)):
                    check(U * (p + q) <= pay + oval * q + mixed * d + bill)
                    tests += 1

            for p, q, d in middle60.options(N, x, 1):
                if p > base and q > d:
                    continue
                if p and q > d and q >= 2 and not audit_lists60.ends(N, x, p, q, d):
                    continue
                compare(p, q, d, 0)
            charges = {e: fees.get(i, 0) for i, e in enumerate(combinations(range(x), 2))}
            for path, lo, hi in ovals62.replay(N, t, base):
                bill = sum(charges[e] for e in path)
                for q, d in audit_lists60.viable(N, x, len(path), lo, hi):
                    compare(len(path), q, d, bill)

            T = (N * x - tau) // 2
            total = (18 - h) * pay + h * (N // 2) * (U - oval)
            total += oval * (comb(N, 2) - T + tau) + tau * mixed + sum(fees.values())
            gaps.append(sel.need(61, 43, T) - Fraction(total, U))
    check(not todo and min(gaps) > 0)
    print("PASS 43-point split bills", len(gaps), tests, min(gaps))


if __name__ == "__main__":
    verify()
