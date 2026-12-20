"""Central 42-rank selections with smooth spares at 61."""

import csv
from collections import Counter
from itertools import combinations
from pathlib import Path

import audit_chains64
import lists60
import selection63 as sel
import singles61
import window43
from audit_120 import check


def finite():
    limits = {u: sel.audit.K(61, u) // 6 for u in range(42, 50)}
    check(all(window43.restoration(u, 55, T) > 0 for u, T in limits.items()))
    tasks = set()
    gaps = []
    for t in range(53, 62):
        for q in range(56, 124 - t):
            T = sum(j < (t - i - j) % q < 42 for i, j in combinations(range(42), 2))
            if T > limits[42]:
                continue
            goal = sel.need(61, 42, T)
            counts = Counter((t - i - j) % q for i, j in combinations(range(42), 2))
            available = sorted((counts[z] for z in range(43, q - 1)), reverse=True)
            for u, limit in limits.items():
                if window43.restoration(u, q, limit) > 0:
                    continue
                k = min(18, 61 - u)
                base = k * audit_chains64.finite(q, 42, t)
                if base + sum(available[:u - 42]) < goal:
                    continue
                check(u > 42 and base < goal, u, q, t)
                for z in range(43, q - 1):
                    w = counts[z]
                    if base + (u - 42) * w < goal or T + w > limits[43]:
                        continue
                    tasks.add((q, t, z))
                    cap = k * audit_chains64.finite(q, 42, t, z)
                    others = sorted((counts[i] for i in range(43, q - 1) if i != z), reverse=True)
                    cap += sum(others[:u - 43]) + u - 43
                    gap = sel.need(61, 43, T + w) - cap
                    check(gap > 0, q, t, z, u, gap)
                    gaps.append(gap)
    print("PASS 42 finite extensions", len(tasks), len(gaps), min(gaps), flush=True)


def smooth(t, field):
    pairs = list(lists60.pairs(t - 41, 82 - t))
    weights = singles61.unpack(field, len(pairs))
    sums = Counter()
    for (side, i, j), fee in zip(pairs, weights):
        z = t - i - j if side == 0 else t - 82 + i + j
        sums[z] += singles61.UNIT - fee
    peak = 0
    for order in range(124 - t, 84):
        amounts = Counter()
        for z, w in sums.items():
            amounts[z % order] += w
        peak = max(peak, max(amounts.values()))
    completed = []
    for i, j in combinations(range(42), 2):
        z = t - i - j
        if z < 0:
            completed.append((1, 41 - j, 41 - i, z))
        if z > 41:
            completed.append((0, i, j, z))
    other = 0
    for q in range(124 - t, 85):
        payments = Counter()
        for (_, _, _, z), v in zip(sorted(completed), weights, strict=True):
            payments[z % q] += singles61.UNIT - v
        other = max(other, max(payments.values()))
    check(peak == other)
    return peak


def literal():
    jobs = {(t, m, g) for t in range(53, 62) for m in range(43, 50) for g in range(83 - t)}
    gaps = []
    with Path(__file__).with_suffix(".csv").open(encoding="ascii") as f:
        for key, cases, *fields in list(csv.reader(f))[1:]:
            t = int(key)
            T = sum(j < t - i - j < 42 for i, j in combinations(range(42), 2))
            tau = sum(0 <= t - 2 * i < 42 and 3 * i != t for i in range(42))
            goal = sel.need(61, 42, T) - tau
            spare = smooth(t, fields[0])
            cache = {}
            for case in cases.split():
                m, g = map(int, case.split("/"))
                jobs.remove((t, m, g))
                if g not in cache:
                    cache[g] = singles61.amount(42, t, 0, g, fields)
                    check(cache[g] == singles61.replay(42, t, 0, g, fields))
                fees, cap = cache[g]
                gap = singles61.UNIT * goal - fees - (61 - m) * cap - (m - 42) * spare
                check(gap > 0, t, m, g, gap)
                gaps.append(gap)
    check(not jobs, len(jobs))
    print("PASS 42 literal extensions", len(gaps), min(gaps))


if __name__ == "__main__":
    finite()
    literal()
