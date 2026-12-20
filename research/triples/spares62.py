"""No primary segment of 43 at 62 for m=44..49. See spares62.md."""

import csv
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path

import audit_chains64
import chords61
import lists60
import selection63 as sel
import singles61
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")


def restoration(u, q, total):
    k = 62 - u
    return 4 * (611 - total) + 3 - u - 2 * comb(k, 2) - q * (k + 1)


@cache
def degrees(t, q):
    deg = [0] * 43
    for i, j in combinations(range(43), 2):
        z = t - i - j
        if q:
            z %= q
        if j < z < 43:
            for a in (i, j, z):
                deg[a] += 2
    return sum(deg) // 6, 19 + sum(max(1, 23 - d) for d in deg)


def finite():
    for u in range(43, 50):
        check(restoration(u, 56, sel.audit.K(62, u) // 6) > 0)
    tasks = set()
    extensions = set()
    least = 1000
    for q in range(57, 127):
        for t in range(63 + 1):
            if not 126 - 2 * t <= q <= 126 - t:
                continue
            T, goal, tau = chords61.target(62, 43, t, q)
            if goal > 399:
                continue
            total, debt = degrees(t, q)
            check(T == total)
            if debt > 116:
                continue
            for m in range(44, 50):
                k = 62 - m
                if q < sel.dense.lower_order(62, m, 43):
                    continue
                fees = sel.spare(43, t, q)
                extra = sum(fees[: m - 43])
                if min(k * ((q + 45) // 8), (k * (q + 39) + tau) // 8) + extra < goal:
                    continue
                check(q < 84)
                tasks.add((q, t))
                base = k * audit_chains64.finite(q, 43, t)
                check(base < goal)
                if base + extra < goal:
                    continue
                # At least one spare completes this many selected pairs.
                counts = Counter((t - i - j) % q for i, j in combinations(range(43), 2))
                for z in range(43, q):
                    w = counts[z]
                    if base + (m - 43) * w < goal:
                        continue
                    extensions.add((q, t, z))
                    cost = k * audit_chains64.finite(q, 43, t, z)
                    cost += sum(fees[: m - 44]) + m - 44
                    new = sel.need(62, 44, T + w)
                    check(cost < new, q, t, z, m, cost, new)
                    least = min(least, new - cost)
    print("PASS finite orders at 43", len(tasks), len(extensions), least, flush=True)


def smooth(t, field):
    c, d = t - 42, 84 - t
    pairs = list(lists60.pairs(c, d))
    levels = [Counter(), Counter()]
    for (h, i, j), fee in zip(pairs, singles61.unpack(field, len(pairs)), strict=True):
        levels[h][(c, d)[h] - i - j] += singles61.UNIT - fee
    for side in levels:
        side[0] = 0
    result = max(
        a + b
        for u, a in levels[0].items()
        for v, b in levels[1].items()
        if not u or not v or u + v > d
    )
    # Reconstruct the two sides from actual pairs, then try every possible
    # order through the point where distinct completions never coincide.
    tax = dict(tuple(map(int, entry.split("="))) for entry in field.split())
    both = []
    for i, j in combinations(range(43), 2):
        k = t - i - j
        if k < 0:
            both.append((1, 42 - j, 42 - i, k))
        if k > 42:
            both.append((0, i, j, k))
    parts = Counter()
    for i, (_, _, _, k) in enumerate(sorted(both)):
        parts[k] += singles61.UNIT - tax.get(i, 0)
    peak = 0
    for q in range(127 - t, 86):
        counts = Counter()
        for k, v in parts.items():
            counts[k % q] += v
        peak = max(peak, max(counts.values()))
    check(result == peak)
    return result


def literal():
    for t in range(54):
        check(degrees(t, 0)[1] > 116)
    jobs = {
        (m, t, g) for m in range(44, 50) for t in range(54, 64) for g in range(85 - t)
    }
    least = singles61.UNIT
    total = len(jobs)
    with TABLE.open(encoding="ascii") as stream:
        for cases, key, *fields in list(csv.reader(stream))[1:]:
            t = int(key)
            T, need, tau = chords61.target(62, 43, t)
            check(T == degrees(t, 0)[0])
            spare = smooth(t, fields[0])
            for case in cases.split():
                m, g = map(int, case.split("/"))
                jobs.remove((m, t, g))
                tax, price = singles61.amount(43, t, 0, g, fields)
                check((tax, price) == singles61.replay(43, t, 0, g, fields))
                cost = tax + price * (62 - m) + spare * (m - 43)
                least = min(least, singles61.UNIT * (need - tau) - cost)
    check(not jobs and least > 0)
    print("PASS separate spare prices", total, least, flush=True)


if __name__ == "__main__":
    literal()
    finite()
