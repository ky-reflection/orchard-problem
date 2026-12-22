"""No split using at least 43 originals at 62 for m=44..49. See spares62.md."""

import csv
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path

import arc65
import audit_arc65
import audit_lists60
import middle60
import selection63 as sel
import spares62
import splits60
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")


def required():
    least = 1000
    check(sel.need(62, 43, 0) > 399)
    for N in range(22, 43):
        x = 43 - N
        tangents = splits60.tangencies(N, x)
        # Restore all holes, allowing every other smooth original in the grid.
        path = Counter(sum(r) % N for r in combinations(range(x), 3))
        top = (N * x - min(tangents)) // 2 + max(path.values(), default=0)
        for u in range(43, min(49, 2 * N) + 1):
            T = min(top, sel.audit.K(62, u) // 6)
            least = min(least, spares62.restoration(u, 2 * N, T))
            top += u // 2
        if 24 <= N <= 29:
            for h in range(7):
                debt = (x + h) * (2 * (43 + h) - 63 - N) + min(tangents)
                if 62 - x - h + max(x + h, debt) <= 116:
                    for tau in tangents:
                        for t in range(N):
                            yield N, h, t, tau
            continue
        for tau in tangents:
            goal = sel.need(62, 43, (N * x - tau) // 2)
            if goal <= 399:
                for m in range(44, 50):
                    check(arc65.outside(62, m, N, x, tau) < goal)
    check(least > 0)
    print("PASS restored splits", least, flush=True)


@cache
def replay(N, t, base):
    x = 43 - N
    seen = set()
    for cut in range(x, N):
        for path in audit_arc65.paths(N, x, t, cut, base):
            lifts = [cut - N + (t - i - j - cut) % N for i, j in path]
            lo = max(max(lifts), max(j for i, j in path)) + 1
            hi = min(min(lifts) + 1, min(i for i, j in path)) + N - 1
            seen.add((path, lo, hi))
    return seen


def verify():
    jobs = set(required())
    count = len(jobs)
    least = 1000
    last = None
    with TABLE.open(encoding="ascii") as stream:
        for row in list(csv.reader(stream))[1:]:
            N, h, t, tau, base, discount, unit, pay, oval, mixed = map(int, row[:-1])
            jobs.remove((N, h, t, tau))
            x = 43 - N
            if N != last:
                last = N
                replay.cache_clear()
                splits60.inequalities.cache_clear()
            fees = dict(tuple(map(int, e.split("="))) for e in row[-1].split())
            check(all(0 <= i < comb(x, 2) and w > 0 for i, w in fees.items()))
            check(discount in (0, 1) and unit > 0 and 0 <= base <= x // 2)
            check(0 <= oval <= (2 - discount) * unit and mixed >= 0)

            def weight(b):
                return unit * (2 * b - discount * max(0, b - 12))

            check(pay >= weight(x // 2) and x + h <= N)
            for p, q, d, edges in splits60.inequalities(N, t, base, 43):
                q = min(q, N - x - h + d)
                check(
                    weight(p + q)
                    <= pay + oval * q + mixed * d + sum(fees.get(i, 0) for i in edges)
                )
            T = (N * x - tau) // 2
            cost = (
                (19 - h) * pay
                + h * (weight(N // 2) - oval * (N // 2))
                + oval * (comb(N, 2) - T + tau)
                + mixed * tau
                + sum(fees.values())
            )
            goal = 440 - T if discount else sel.need(62, 43, T)
            least = min(least, goal - Fraction(cost, 2 * unit))

            # Replay with actual cuts and every allowed oval count.
            fee = {e: fees.get(i, 0) for i, e in enumerate(combinations(range(x), 2))}

            def compare(p, q, d, bill):
                if q - d <= N - x - h:
                    b = p + q
                    w = min(2 * b, b + 12) if discount else 2 * b
                    check(unit * w <= pay + oval * q + mixed * d + bill)

            for p, q, d in middle60.options(N, x, 1):
                if p > base and q > d:
                    continue
                if p and q > d and q >= 2 and not audit_lists60.ends(N, x, p, q, d):
                    continue
                compare(p, q, d, 0)
            for path, lo, hi in replay(N, t, base):
                bill = sum(fee[e] for e in path)
                for q, d in audit_lists60.viable(N, x, len(path), lo, hi):
                    compare(len(path), q, d, bill)
            available = comb(N, 2) - T + tau - h * (N // 2)
            spare = 2 * (N // 2) - discount * max(0, N // 2 - 12)
            total = (19 - h) * pay + h * spare * unit + sum(fee.values())
            total += oval * available + mixed * tau
            bound = 440 - T if discount else max(855 - 3 * T, 440 - T)
            check(total < 2 * unit * bound)
    check(not jobs and least > 0)
    print("PASS all split prices at 43", count, least)


if __name__ == "__main__":
    verify()
