"""No 43-rank path in any remaining population at 61. See window43.md."""

import csv
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path

import audit_chains64
import chords61
import selection63 as sel
import singles61
import spares62
from audit_120 import check


def restoration(u, q, T):
    return 4 * (591 - T) + 3 - u - 2 * comb(61 - u, 2) - q * (62 - u)


@cache
def debt(t, q):
    partners = [0] * 43
    for i, j in combinations(range(43), 2):
        z = t - i - j
        if q:
            z %= q
        if j < z < 43:
            for v in (i, j, z):
                partners[v] += 2
    return sum(max(0, 24 - d) for d in partners)


def finite():
    check(sel.need(61, 43, 0) > 378)
    limits = {u: sel.audit.K(61, u) // 6 for u in range(43, 50)}
    check(all(restoration(u, 57, T) > 0 for u, T in limits.items()))
    cases = set()
    gaps = []
    for q in range(58, 127):
        for t in range(64):
            if not 126 - 2 * t <= q <= 126 - t:
                continue
            T, B, tau = chords61.target(61, 43, t, q)
            if T > limits[43] or B > 378 or debt(t, q) > 114:
                continue
            for u, bound in limits.items():
                if restoration(u, q, bound) > 0:
                    continue
                # Off-coset smooth originals contribute zero.
                k = 61 - u
                spare = sum(sel.spare(43, t, q)[:u - 43])
                if min(k * ((q + 45) // 8), (k * (q + 39) + tau) // 8) + spare < B:
                    continue
                check(q < 84)
                cases.add((q, t))
                gap = B - spare - k * audit_chains64.finite(q, 43, t)
                check(gap > 0, q, t, u, gap)
                gaps.append(gap)
    print("PASS 43-rank finite orders", len(cases), len(gaps), min(gaps), flush=True)


def literal():
    check(all(debt(t, 0) > 114 for t in range(51)))
    jobs = {(m, t, g) for m in range(43, 50) for t in range(51, 64) for g in range(85 - t)}
    gaps = []
    for file in (Path(__file__).with_suffix(".csv"), spares62.TABLE):
        with file.open(encoding="ascii") as f:
            for a, b, *fields in list(csv.reader(f))[1:]:
                old = file == spares62.TABLE
                t, cases = (int(b), a) if old else (int(a), b)
                T, B, tau = chords61.target(61, 43, t)
                check(51 <= t <= 63 and len(fields) == 3)
                spare = spares62.smooth(t, fields[0])
                for item in cases.split():
                    m, g = map(int, item.split("/"))
                    fees, cap = singles61.amount(43, t, 0, g, fields)
                    check((fees, cap) == singles61.replay(43, t, 0, g, fields))
                    for size in ((43, m) if old and m == 44 else (m,)):
                        jobs.remove((size, t, g))
                        cost = fees + (61 - size) * cap + (size - 43) * spare
                        gap = singles61.UNIT * (B - tau) - cost
                        check(gap > 0, size, t, g, gap)
                        gaps.append(gap)
    check(not jobs)
    print("PASS 43-rank literal lists", len(gaps), min(gaps))


if __name__ == "__main__":
    finite()
    literal()
