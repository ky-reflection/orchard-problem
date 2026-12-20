"""Central path sums and full splits at 42 of 61. See disk42.md."""

import csv
from itertools import combinations
from pathlib import Path

import audit_chains64
import selection63
import singles61
from audit_120 import check


def verify():
    jobs = {}
    for t in range(54, 62):
        for q in [0, *range(56, 124 - t)]:
            pairs = [(a, b, (t - a - b) % q if q else t - a - b)
                     for a, b in combinations(range(42), 2)]
            T = sum(b < c < 42 for a, b, c in pairs)
            tau = sum(c in (a, b) for a, b, c in pairs)
            goal = selection63.need(61, 42, T)
            if q and 19 * audit_chains64.finite(q, 42, t) < goal:
                continue
            for g in ([82 - t] if q else range(83 - t)):
                jobs[t, q, g] = goal - tau
    gaps = []
    with Path(__file__).with_suffix(".csv").open(encoding="ascii") as stream:
        for t, q, widths, *fields in list(csv.reader(stream))[1:]:
            t, q = int(t), int(q)
            check(len(fields) == 3)
            for g in map(int, widths.split()):
                goal = jobs.pop((t, q, g))
                fees, cap = singles61.amount(42, t, q, g, fields)
                check((fees, cap) == singles61.replay(42, t, q, g, fields))
                gaps.append(singles61.UNIT * goal - fees - 19 * cap)
    check(not jobs and min(gaps) > 0, jobs, min(gaps))
    print("PASS central paths at 42", len(gaps), min(gaps))


if __name__ == "__main__":
    verify()
