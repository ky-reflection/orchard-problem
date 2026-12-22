"""Exclude 42-point splits in the remaining seven populations."""

import csv
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from pathlib import Path

import disk42
import enlarge42
import selection63
import splits60
import window43
from audit_120 import check


def verify():
    margin = 1000
    for N in range(21, 43):
        x = 42 - N
        upper = (N * x - min(splits60.tangencies(N, x))) // 2
        upper += max(Counter(sum(r) % N for r in combinations(range(x), 3)).values(), default=0)
        for u in range(42, min(2 * N, 49) + 1):
            T = min(upper, selection63.audit.K(61, u) // 6)
            margin = min(margin, window43.restoration(u, 2 * N, T))
            upper += u // 2
        if 23 <= N <= 28:
            continue
        for tau in splits60.tangencies(N, x):
            B = selection63.need(61, 42, (N * x - tau) // 2)
            if B > 399:
                continue
            for p, q, d in splits60.choices(N, x):
                if p or q <= disk42.zero(N, x, d):
                    for k in range(12, 19):
                        check(k * (p + q) + (19 - k) * (N // 2) < B, N, p, q, d, k)
    check(margin > 0)
    keep = defaultdict(dict)
    jobs = disk42.required()
    with Path(disk42.__file__).with_suffix(".csv").open(encoding="ascii") as f:
        for row in list(csv.reader(f))[1:]:
            N, t, sig, _, halves, U, pay, oval, mixed, seven = map(int, row[:-1])
            for j in (1, 2):
                if halves & j:
                    jobs.remove((N, t, sig, j))
            x = 42 - N
            tau = sum((sig - 2 * i) % N < x for i in range(N))
            T = (N * x - tau) // 2
            bill = oval * (comb(N, 2) - T + tau) + tau * mixed + 6 * seven
            bill += sum(int(term.split("=")[1]) for term in row[-1].split())
            check(0 <= oval <= U)
            for h in range(min(7, N - x) + 1):
                if (x + h) * (22 + 2 * h - N) + tau > 114:
                    continue
                cost = (19 - h) * max(pay, U * (x // 2)) + h * (N // 2) * (U - oval) + bill
                excess = cost // U - 420 + T
                if excess >= max(2 * (192 - T), comb(h, 2) + max(0, 192 - T)):
                    cases = keep[N, h]
                    cases[t] = max(cases.get(t, 0), excess)
    check(not jobs)
    results = {k: (len(v), max(v.values())) for k, v in keep.items()}
    check(results == {
        (24, 1): (16, 0), (24, 2): (16, 1),
        (25, 1): (19, 1), (25, 2): (19, 3), (25, 3): (9, 5),
        (26, 1): (20, 2), (26, 2): (24, 5), (26, 3): (24, 8), (26, 4): (24, 11),
    }, results)
    print("PASS initial 42-point filter", margin, sum(v[0] for v in results.values()))
    enlarge42.verify(results)
    print("PASS no 42-point split for populations 43 through 49 at 61")


if __name__ == "__main__":
    verify()
