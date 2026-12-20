"""Weighted pair lists for 42 consecutive smooth originals at 60. See lists60.md."""

import csv
from collections import Counter
from itertools import combinations
from pathlib import Path

import audit72
import audit_segment
import chains64
import fan_labels_dense_audit as dense
import selection63
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")
UNIT = 10000
OMIT = tuple(range(56, 68))


def pairs(c, d):
    for side, width in enumerate((c, d)):
        for i, j in combinations(range(width), 2):
            if i + j < width:
                yield side, i, j


def separate(rows):
    # Longest weighted chain in one of the two separate lists.
    states = {}
    for x, y, z, w in sorted(rows):
        states[x, y, z] = w + max(
            (v for (a, b, h), v in states.items() if a < x and b > y and h < z),
            default=0,
        )
    return max(states.values(), default=0)


def common(rows):
    # High pairs come before low pairs. Both kinds are required.
    states = {}
    answer = 0
    for x, y, z, high, w in sorted(rows):
        current = {(0, 0): w} if high else {}
        for (a, b, h), costs in states.items():
            if a >= x or b <= y or h >= z:
                continue
            for (u, v), value in costs.items():
                i, j = u + (b - y == 2), v + (b - y == 3)
                if i <= 3 and j <= 6:
                    current[i, j] = max(current.get((i, j), 0), value + w)
        states[x, y, z] = current
        if not high and current:
            answer = max(answer, max(current.values()))
    return answer


def upper(t, g, charges, *, end=41, others=18, spares=True):
    c, d = t - end, 2 * end - t
    lists = ([], [])
    mixed = []
    spare = Counter()
    labels = list(pairs(c, d))
    check(all(0 <= i < len(labels) and 0 < z <= UNIT for i, z in charges.items()))
    for h, (side, i, j) in enumerate(labels):
        b = (c, d)[side] - i - j
        w = UNIT - charges.get(h, 0)
        spare[side, b] += w
        a = sorted((2 * i, 2 * j, 2 * (b - g) - 1))
        lists[side].append((*a, w))
        if b <= g:
            triple = (-b, end - j, end - i) if side else (i, j, end + b)
            mixed.append((*triple, side, w))
    cap = max(UNIT * ((2 * d + 1) // 5), common(mixed), sum(map(separate, lists)))
    if not spares:
        return sum(charges.values()) + others * cap
    # A smooth spare can use both levels only if its two lifts
    # differ by at least the first single-sum order end+1+d.
    smooth = max(spare[0, u] + spare[1, v] for u in range(c + 1)
                 for v in range(d + 1) if u + v > d or not u * v)
    return sum(charges.values()) + others * max(cap, smooth)


def literal():
    used = set()
    best = 10 ** 9
    with TABLE.open(encoding="ascii") as stream:
        rows = csv.reader(stream)
        check(next(rows) == ["sum", "widths", "charges"])
        for t, widths, payments in rows:
            t = int(t)
            charges = dict(tuple(map(int, part.split("="))) for part in payments.split())
            tau = sum(0 <= t - 2 * i < 42 and 3 * i != t for i in range(42))
            goal = selection63.need(60, 42, audit_segment.triples(42)[t]) - tau
            for g in map(int, widths.split()):
                check((t, g) not in used)
                used.add((t, g))
                gap = UNIT * goal - upper(t, g, charges)
                check(gap > 0, t, g, gap)
                best = min(best, gap)
    check(used == {(t, g) for t in range(56, 62) for g in range(83 - t)})
    print("PASS common, separate and spare prices", len(used), "margin", best, "/", UNIT)


def multiple():
    for m in range(42, 49):
        best = 1000
        for t in range(56, 62):
            for q in range(dense.lower_order(60, m, 42), 124 - t):
                check(41 < q < 82)
                T = sum(audit_segment.triples(42)[j] for j in range(t % q, 124, q))
                if 6 * T > audit72.K(60, m):
                    continue
                bound = chains64.finite(q, 42, t) * (60 - m)
                bound += sum(selection63.spare(42, t, q)[:m - 42])
                gap = selection63.need(60, 42, T) - bound
                check(gap > 0)
                best = min(best, gap)
        print("PASS multiple sums", m, "gap", best if best < 1000 else "no order")


def verify():
    multiple()
    literal()


if __name__ == "__main__":
    verify()
