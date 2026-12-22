"""Weighted 41-paths with a smooth spare at 61. See spare41.md."""

import csv
from collections import Counter
from itertools import combinations
from pathlib import Path

import chords61
import lists60
import shortarc61
import singles61
from audit_120 import check


def literal(t, q, prices):
    c, d = t - 40, 80 - t
    levels = [40 + c - i - j if h == 0 else i + j - d
              for h, i, j in lists60.pairs(c, d) if not q or 40 + (d if h else c) - i - j < q]
    fees = singles61.unpack(prices, len(levels))
    amount = 0
    for order in ([q] if q else range(121 - t, 82)):
        parts = Counter()
        for z, w in zip(levels, fees):
            parts[z % order] += singles61.UNIT - w
        amount = max(amount, max(parts.values()))
    return amount


def verify():
    todo = set()
    arcs = {}
    with Path(shortarc61.__file__).with_suffix('.csv').open(encoding="ascii") as stream:
        for t, q, payments in list(csv.reader(stream))[1:]:
            arcs[int(t), int(q)] = payments
    arcs[57, 59] = arcs[57, 58]
    gaps = []
    for t in range(55, 61):
        for q in [0, *range(53, 121 - t)]:
            if (t, q) not in arcs:
                for g in ([80 - t] if q else range(81 - t)):
                    todo.add((t, q, g))
                continue
            T = chords61.target(61, 41, t, q)[0]
            counts = Counter((t - i - j) % q for i, j in combinations(range(41), 2))
            w = max([0] + [v for z, v in counts.items() if z >= 41 and T + v <= 220])
            fees = {}
            for term in arcs[t, q].split():
                pair, value = term.split("=")
                fees[tuple(map(int, pair.split("-")))] = int(value)
            cap = shortarc61.pencil(q, t, fees)
            gap = (401 - T - w) * shortarc61.UNIT - sum(fees.values()) - 19 * cap
            check(gap > 0, t, q, gap)
            gaps.append(gap)
    values = []
    for f in ("longlist61.csv", "smooth41.csv"):
        with Path(__file__).with_name(f).open(encoding="ascii") as stream:
            for t, q, widths, *fields in list(csv.reader(stream))[1:]:
                t, q = int(t), int(q)
                if f == "longlist61.csv" and t != 55:
                    continue
                T, _, tau = chords61.target(61, 41, t, q or None)
                spare = literal(t, q, fields[0])
                for g in map(int, widths.split()):
                    todo.remove((t, q, g))
                    fees, cap = singles61.amount(41, t, q, g, fields)
                    check((fees, cap) == singles61.replay(41, t, q, g, fields))
                    goal = 401 - T - tau + 8 * (t == 55)
                    gap = singles61.UNIT * goal - fees - 19 * cap - spare
                    check(gap > 0, t, q, g, gap)
                    values.append(gap)
    check(not todo, todo)
    print("PASS spare path prices", len(gaps), min(gaps), len(values), min(values))


if __name__ == "__main__":
    verify()
