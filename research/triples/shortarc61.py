"""Exclude central sums on the full 41-path. See shortarc61.md."""

import csv
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path

import audit72
import chords61
import singles61
from audit_120 import check

UNIT = 10000


def pencil(q, t, fees):
    groups = defaultdict(list)
    for a in range(2 * q):
        for b in range(a, min(a + q, 2 * q)):
            c = b + (t - a - 2 * b) % q
            if c >= min(a + q, 2 * q):
                continue
            pair = tuple(sorted({x % q for x in (a, b, c) if x % q <= 40}))
            if len(pair) == 2:
                groups[a + b + c].append((a, b, c, UNIT - fees.get(pair, 0)))

    starts = defaultdict(Counter)
    for rows in groups.values():
        states = {}
        for a, b, c, w in rows:
            here = Counter({(a, 0, 0): w}) if a < q else Counter()
            for (x, y, z), costs in states.items():
                if x < a and b < y and z < c:
                    for (u, i, j), value in costs.items():
                        k, l = i + (y - b == 2), j + (y - b == 3)
                        if c < u + q and k <= 3 and l <= 6:
                            here[u, k, l] = max(here[u, k, l], value + w)
            states[a, b, c] = here
            for (u, i, j), value in here.items():
                starts[u][c, i, j] = max(starts[u][c, i, j], value)

    @cache
    def rest(a, stop, count, k, l):
        if a >= min(q, stop) or not count:
            return 0
        best = rest(a + 1, stop, count, k, l)
        for (c, i, j), value in starts[a].items():
            if c < stop and i <= k and j <= l:
                best = max(best, value + rest(c + 1, stop, count - 1, k - i, l - j))
        return best

    return max(w + rest(c + 1, a + q, 2, 3 - i, 6 - j)
               for a in range(q) for (c, i, j), w in starts[a].items())


def verify():
    jobs = {}
    check(audit72.K(61, 41) // 6 == 209)
    for t in range(55, 61):
        for q in [0, *range(41, 121 - t)]:
            T, _, tau = chords61.target(61, 41, t, q or None)
            if T > 209:
                continue
            check(not q or 53 <= q <= 65)
            for g in ([80 - t] if q else range(81 - t)):
                jobs[t, q, g] = 401 - T, tau
    count = len(jobs)
    gaps = []
    with Path(__file__).with_suffix(".csv").open(encoding="ascii") as stream:
        rows = csv.reader(stream)
        check(next(rows) == ["t", "order", "fees"])
        for t, q, payments in rows:
            t, q = int(t), int(q)
            goal, _ = jobs.pop((t, q, 80 - t))
            check(q > 0)
            fees = {}
            for item in payments.split():
                pair, w = item.split("=")
                i, j = map(int, pair.split("-"))
                check(0 <= i < j <= 40 and (i, j) not in fees and 0 < int(w) <= UNIT)
                fees[i, j] = int(w)
            cap = pencil(q, t, fees)
            gap = UNIT * goal - sum(fees.values()) - 20 * cap
            check(gap > 0, t, q, cap, gap)
            gaps.append(gap)
    literal = []
    with Path(__file__).with_name("longlist61.csv").open(encoding="ascii") as stream:
        rows = csv.reader(stream)
        check(next(rows) == ["t", "order", "widths", "pairs", "low", "high"])
        for t, q, widths, *fields in rows:
            t, q = int(t), int(q)
            check(len(fields) == 3)
            for g in map(int, widths.split()):
                goal, tau = jobs.pop((t, q, g))
                fees, cap = singles61.amount(41, t, q, g, fields)
                check((fees, cap) == singles61.replay(41, t, q, g, fields))
                gap = singles61.UNIT * (goal - tau) - fees - 20 * cap
                check(gap > 0, t, q, g, gap)
                literal.append(gap)
    check(not jobs, list(jobs))
    print("PASS central 41-path", count, len(gaps), min(gaps), len(literal), min(literal))


if __name__ == "__main__":
    verify()
