"""Reverse the finite paths, constructing arcs by completing selected pairs."""

import csv
from collections import defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path

from audit_120 import check


def replay(q, t, payments):
    fees = {}
    for item in payments.split():
        ranks, value = item.split("=")
        a, b = map(int, ranks.split("-"))
        fees[40 - b, 40 - a] = int(value)
    rows = defaultdict(set)
    T = 0
    for i, j in combinations(range(41), 2):
        k = (120 - t - i - j) % q
        if k <= 40 and k not in (i, j):
            T += k > j
            continue
        for turns in combinations_with_replacement((0, 1), 3):
            a, b, c = sorted(x + q * y for x, y in zip(sorted((i, j, k)), turns[::-1]))
            if c - a < q:
                rows[a + b + c].add((a, b, c, 10000 - fees.get((i, j), 0)))

    arcs = defaultdict(dict)
    for group in rows.values():
        past = []
        for a, b, c, price in sorted(group, reverse=True):
            states = {(c, 0, 0): price}
            for x, y, z, after in past:
                if x <= a or b <= y or z <= c:
                    continue
                for (end, i, j), value in after.items():
                    u = i + (b - y == 2)
                    v = j + (b - y == 3)
                    if end < a + q and u <= 3 and v <= 6:
                        key = end, u, v
                        states[key] = max(states.get(key, 0), price + value)
            past.append((a, b, c, states))
            for key, value in states.items():
                arcs[a][key] = max(arcs[a].get(key, 0), value)

    # Cut immediately before the first mark and allow translated starts.
    @cache
    def pack(lo, hi, n, i, j):
        if not n or hi <= lo:
            return 0
        bound = pack(lo + 1, hi, n, i, j)
        for (end, u, v), price in arcs[lo].items():
            if end < hi and u <= i and v <= j:
                bound = max(bound, price + pack(end + 1, hi, n - 1, i - u, j - v))
        return bound

    peak = max(pack(i, i + q, 3, 3, 6) for i in range(q))
    return (401 - T) * 10000 - 20 * peak - sum(fees.values())


def verify():
    with Path(__file__).with_name("shortarc61.csv").open(encoding="ascii") as f:
        gaps = [replay(int(q), int(t), fees) for t, q, fees in list(csv.reader(f))[1:]]
    check(len(gaps) == 49 and min(gaps) == 95000)
    print("PASS reverse finite 41-path", len(gaps), min(gaps))


if __name__ == "__main__":
    verify()
