"""Endpoint and pair-sum payments on a single list. See chords61.md."""

import csv
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path

import audit72
import audit_chains64
import audit_chords61
import audit_lists60
import chords61
import cross61
import exclusive68
import lists60
import six62
import tiers61
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")
UNIT = 100000
# n, number on primary, first and last reflected sum, outside triples needed
CASES = ((61, 41, 55, 60, 3), (62, 43, 54, 59, 0))


def unpack(text, count):
    result = [0] * count
    for field in text.split():
        i, v = map(int, field.split("="))
        check(0 <= i < count and 0 < v <= UNIT and not result[i])
        result[i] = v
    return result


def amount(s, t, q, g, fields):
    S = s - 1
    c, d = t - S, 2 * S - t
    widths = (c, d)
    pairs = [
        (h, i, j)
        for h, i, j in lists60.pairs(c, d)
        if not q or S + widths[h] - i - j < q
    ]
    fees = unpack(fields[0], len(pairs))
    sep = [[], []]
    same = []
    top = 0
    for h, w in enumerate(widths):
        a = unpack(fields[1 + h], 2 * d + 1)
        count = (2 * w + 1) // 5
        over = 0
        for (side, i, j), cost in zip(pairs, fees):
            if h != side:
                continue
            b = w - i - j
            v = UNIT - cost
            over = max(over, v - a[i] - a[j] - a[d + i + j] - a[-1])
            sep[h].append((*sorted((2 * i, 2 * j, 2 * (b - g) - 1)), v))
            if b <= g:
                positions = (-b, S - j, S - i) if h else (i, j, S + b)
                same.append((*positions, h, v))
        top = max(top, sum(a[:-1]) + count * (a[-1] + over))
    return sum(fees), max(top, lists60.common(same), sum(map(lists60.separate, sep)))


def replay(s, t, q, g, fields):
    end = s - 1
    d = 2 * end - t
    sides = [[], []]
    for i, j in combinations(range(s), 2):
        u = t - i - j
        if q and u % q < s:
            continue
        if u < 0:
            sides[1].append((end - j, end - i, -u))
        if u > end:
            sides[0].append((i, j, u - end))
    fs = [dict(tuple(map(int, p.split("="))) for p in f.split()) for f in fields]
    tax, low, high = fs
    both = []
    separate = 0
    best = 0
    for h, bill in enumerate((low, high)):
        base = len(sides[0]) if h else 0
        arcs = []
        shift = 0
        for index, (i, j, b) in enumerate(sorted(sides[h]), base):
            v = UNIT - tax.get(index, 0)
            shift = max(shift, v - sum(bill.get(a, 0) for a in (i, j, d + i + j)))
            arcs.append((*sorted((3 * i, 3 * j, 3 * (b - g) - 2)), v))
            if b <= g:
                coords = (i, j, end + b)
                if h:
                    coords = tuple(end - a for a in coords[::-1])
                both.append((*coords, v))
        separate += audit_lists60.longest(arcs, False)
        per = max(shift, bill.get(2 * d, 0))
        w = d if h else end - d
        count = max(
            r for r in range(w + 1) if r * (2 * r - 1) <= r * (w - 1) - comb(r, 2)
        )
        best = max(best, per * count + sum(v for k, v in bill.items() if k != 2 * d))
    return sum(tax.values()), max(
        separate, best, audit_lists60.longest(both, True, end)
    )


def verify():
    jobs = {}
    for n, s, first, last, exterior in CASES:
        k = n - s
        for t in range(first, last + 1):
            d = 2 * s - 2 - t
            for q in [0, *range(s, 3 * s - 2 - t)]:
                cnt = Counter()
                for i, j in combinations(range(s), 2):
                    z = t - i - j
                    if q:
                        z %= q
                    if z in (i, j):
                        cnt["tangent"] += 1
                    elif j < z < s:
                        cnt["triple"] += 1
                T = cnt["triple"]
                if 6 * T > audit72.K(n, s):
                    continue
                goal = max(
                    (591 if n == 61 else 611) - T - comb(k, 2) + 2 * exterior,
                    comb(s, 2) - 3 * T - n + 4 + ((k + 1) // 2 if n == 62 else 0),
                )
                if q:
                    check(s < q < 2 * (s - 1))
                    if k * audit_chains64.finite(q, s, t) < goal:
                        continue
                for g in [d] if q else range(d + 1):
                    jobs[n, s, t, q, g] = goal - cnt["tangent"]
    least = {}
    total = len(jobs)
    with TABLE.open(encoding="ascii") as stream:
        for n, s, t, q, gs, *fields in list(csv.reader(stream))[1:]:
            n, s, t, q = map(int, (n, s, t, q))
            for g in map(int, gs.split()):
                goal = jobs.pop((n, s, t, q, g))
                fees, cap = amount(s, t, q, g, fields)
                check((fees, cap) == replay(s, t, q, g, fields))
                gap = UNIT * goal - fees - (n - s) * cap
                check(gap > 0, n, s, t, q, g, gap)
                least[n] = min(gap, least.get(n, gap))
    check(not jobs)
    for size, t in [(24, 33), (24, 34)]:
        chords61.survive(
            size, [r for r in combinations(range(size), 3) if sum(r) == t], 3
        )
    for x in range(10, 13):
        N = 24 - x
        for shift in range(2):
            chords61.survive(
                24,
                [
                    (i, j, N + a)
                    for i, j in combinations(range(N), 2)
                    if (a := (shift - i - j) % N) < x
                ],
                3,
            )
    for t in (33, 34):
        rows = [r for r in combinations(range(24), 3) if sum(r) == t]
        check(audit_chords61.deletion(rows, 3, set(range(24))))
    for N in range(12, 15):
        for e in range(2):
            rows = [
                (i, j, N + h)
                for i, j in combinations(range(N), 2)
                if (h := (e - i - j) % N) < 24 - N
            ]
            check(audit_chords61.deletion(rows, 3, set(range(24))))
    print("PASS single lists", total, least)


def full_path():
    # A full path has no interior labels available to another step.
    domains = [[] for _ in range(127)]
    counts = Counter()
    for a, b, c in combinations(range(43), 3):
        counts[a + b + c] += 1
        if 0 < a and c < 42 and min(b - a, c - b) >= 3:
            domains[a + b + c].append((a, b, c))
    for q in range(44, 128):
        for t in range(q):
            sums = range(t, 127, q)
            if any(54 <= u <= 72 for u in sums) or sum(counts[u] for u in sums) > 231:
                continue
            check(sum(len(domains[u]) for u in sums if len(domains[u]) >= 21) <= 145)
    for t in range(54):
        check(exclusive68.dense.priced(tuple(domains[t]), 324))
    for v in range(21, 146):
        for j in range(tiers61.width(v), 3 * v + 1):
            if 6 * v - 12 * j + 66 <= 324:
                check(6 * v - 13 * (j - 9) - 42 + 36 <= 331)
                check(12 * v - 27 * (j - 9) - 84 + 72 <= 633)
    for vs in cross61.sums(145, 21):
        check(len(vs) > 1)
        loss = sum(tiers61.width(v) - 9 for v in vs)
        check(6 * sum(vs) - 13 * loss - 42 * len(vs) + 36 <= 335)
        check(12 * sum(vs) - 27 * loss - 84 * len(vs) + 72 <= 633)
    low, high = six62.local(62)
    check(tiers61.packed(last=26, n=62, primary=43) == 66)
    check(335 + 76 < low and 633 + 66 < 2 * high)
    print("PASS full path at 43 of 62")


if __name__ == "__main__":
    verify()
    full_path()
