"""Reverse chain checks, direct residue counts and binary deletion trees."""

import csv
from collections import Counter
from itertools import combinations
from math import comb

import audit_chains64
import audit_lists60
import chords61
import lists60
from audit_120 import check


def reverse():
    covered = Counter()
    with chords61.TABLE.open(encoding="ascii") as stream:
        for n, s, t, widths, fees in list(csv.reader(stream))[1:]:
            n, s, t = int(n), int(s), int(t)
            end = s - 1
            links = [[], []]
            triples = tangents = 0
            for i, j in combinations(range(s), 2):
                h = t - i - j
                if h < 0:
                    links[1].append((end - j, end - i, -h))
                elif h > end:
                    links[0].append((i, j, h - end))
                else:
                    tangents += h in (i, j)
                    triples += h > j
            residual = [[10000] * len(row) for row in links]
            fees = dict(tuple(map(int, z.split("="))) for z in fees.split())
            for i, fee in fees.items():
                if i < len(links[0]):
                    residual[0][i] -= fee
                else:
                    residual[1][i - len(links[0])] -= fee
            target = max(
                comb(s, 2) - 3 * triples - n + 4 + ((n - s + 1) // 2 if n == 62 else 0),
                (591 if n == 61 else 611) - triples - comb(n - s, 2),
            )
            for g in map(int, widths.split()):
                arcs = [[], []]
                same = []
                levels = Counter()
                for side in (0, 1):
                    for (i, j, h), v in zip(sorted(links[side]), residual[side]):
                        z = 3 * (h - g) - 2
                        arcs[side].append((*sorted((3 * i, 3 * j, z)), v))
                        pos = (i, j, end + h)
                        if side:
                            pos = tuple(end - u for u in pos[::-1])
                        levels[-h if side else end + h] += v
                        if h <= g:
                            same.append((*pos, v))
                top = max(
                    10000 * ((4 * end - 2 * t + 1) // 5),
                    sum(audit_lists60.longest(row, False) for row in arcs),
                    audit_lists60.longest(same, True, end),
                )
                if (n, s) in ((61, 43), (62, 44)):
                    top = max(top, max(levels.values()))
                    for a, b in combinations(levels, 2):
                        if abs(a - b) > 3 * end - t:
                            top = max(top, levels[a] + levels[b])
                paid = (n - s) * top + sum(fees.values())
                check(
                    paid
                    == lists60.upper(
                        t,
                        g,
                        fees,
                        end=end,
                        others=n - s,
                        spares=(n, s) in ((61, 43), (62, 44)),
                    )
                )
                check(paid < 10000 * (target - tangents + 8 * (s == 41)))
                if s == 41:
                    check(paid < 1860000)
                covered[n, s, t, g] += 1
    expected = {
        (n, s, t, g)
        for n, s, a in [(61, 41, 59), (61, 43, 58), (62, 43, 60), (62, 44, 57)]
        for t in range(a, (3 * s - 3) // 2 + 1)
        for g in range(2 * s - t - 1)
    }
    check(covered == Counter(expected))
    print("PASS reversed price lists", len(expected), flush=True)


def finite():
    for n, s, first, last in [
        (61, 41, 59, 41),
        (61, 43, 58, 49),
        (62, 43, 60, 43),
        (62, 44, 57, 49),
    ]:
        for t in range(first, (3 * s - 3) // 2 + 1):
            for q in range(s, 3 * s - 2 - t):
                levels = Counter()
                tangents = triples = 0
                for i, j in combinations(range(s), 2):
                    h = (t - i - j) % q
                    if h >= s:
                        levels[h] += 1
                    else:
                        tangents += h in (i, j)
                        triples += h > j
                for m in range(s, last + 1):
                    if (591 if n == 61 else 611) - triples < (m * (n - m) - n + 5) // 2:
                        continue
                    k = n - m
                    if all(
                        (n - u) * (2 * u - n + 1) > n - 4 + 2 * k * ((q + 45) // 8)
                        for u in range(s, min(q, m) + 1)
                    ):
                        continue
                    check(s < q < 2 * s - 2)
                    low = max(
                        comb(s, 2)
                        - 3 * triples
                        - n
                        + 4
                        + ((n - s + 1) // 2 if n == 62 else 0),
                        (591 if n == 61 else 611)
                        - triples
                        - comb(n - s, 2)
                        + 8 * (s == 41),
                    )
                    if s == 41 and q >= 59:
                        check(low - tangents >= 186)
                    else:
                        cost = k * audit_chains64.finite(q, s, t)
                        check(
                            cost + sum(sorted(levels.values(), reverse=True)[: m - s])
                            < low
                        )
        print("PASS reversed orders", n, s, flush=True)


def deletion(rows, target, free, left=9):
    # Branch on using the most frequent available label or keeping it.
    if len(rows) < target:
        return False
    if not left:
        return True
    degree = Counter(i for r in rows for i in r if i in free)
    top = degree.most_common(left)
    if len(rows) - sum(d for i, d in top) >= target:
        return True
    i = top[0][0]
    choices = free - {i}
    return deletion(
        [r for r in rows if i not in r], target, choices, left - 1
    ) and deletion(rows, target, choices, left)


def secondary():
    for s, t, z in [(25, 34, 4), (25, 35, 4), (25, 36, 4), (28, 39, 10)]:
        rows = [
            (i, j, t - i - j) for i, j in combinations(range(s), 2) if j < t - i - j < s
        ]
        check(deletion(rows, z, set(range(s))))
    for N in range(13, 20):
        for x in range(max(25 - N, 10), min(N, 29 - N) + 1):
            for e in range(2):
                rows = [
                    (i, N + j, N + h)
                    for i in range(x)
                    for j in range(N)
                    if (h := (e - i - j) % N) > j
                ]
                check(deletion(rows, 4, {*range(x), *range(N, 2 * N)}))
    print("PASS binary deletion trees", flush=True)


if __name__ == "__main__":
    chords61.verify()
    secondary()
    reverse()
    finite()
