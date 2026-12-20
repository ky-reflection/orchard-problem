"""Recheck the same-component charges from right to left, with a moving cut."""

import csv
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb

import pencils62
from audit_120 import check
from pencils62 import CASES, TABLE


def entries(x, t, j, N):
    # Use offsets measured from B instead of A. Index pairs by path and rank.
    P = 2 * N
    origins = (N + 2 * (j - t), 0)
    ranks = [
        (origins[int(i >= x)] + 4 * (i if i < x else i - x)) % P for i in range(46)
    ]
    check(len(set(ranks)) == 46)
    occupied = set(ranks)
    out = []
    tangent = internal = 0
    for i, h in combinations(ranks, 2):
        z = (4 * j - i - h) % P
        if z in occupied:
            tangent += z in (i, h)
            internal += z not in (i, h)
        else:
            out.append(tuple(sorted((i, h, z))))
    check(internal % 3 == 0)
    need = max(comb(46, 2) - internal - 50, 611 - internal // 3 - comb(16, 2))
    return need - tangent, out


def price(P, rows, weights):
    # Anchor the last right slot in [0,P). Extend each chain backwards.
    groups = defaultdict(list)
    for (a, b, c), w in zip(rows, weights, strict=True):
        if not w:
            continue
        for _ in range(4):
            groups[a + b + c].append((c, b, a, w))
            a, b, c = c - P, a, b
    spans = defaultdict(Counter)
    for records in groups.values():
        later = []
        for c, b, a, w in sorted(records, reverse=True):
            ends = {c: w} if c >= 0 else {}
            for r, h, left, costs in later:
                if c < r and b > h and a < left:
                    for end, cost in costs.items():
                        if end < a + P and cost + w > ends.get(end, 0):
                            ends[end] = cost + w
            later.append((c, b, a, ends))
            for end, cost in ends.items():
                spans[end][a] = max(spans[end][a], cost)

    # Linear interval packing plus the option of one span through zero.
    @cache
    def linear(left, right, count):
        ans = 0
        for end, choices in spans.items():
            if left < end < right:
                for start, value in choices.items():
                    if start > left:
                        extra = linear(left, start, count - 1) if count > 1 else 0
                        ans = max(ans, value + extra)
        return ans

    result = linear(-1, P, 3)
    for end, choices in spans.items():
        for start, value in choices.items():
            if start < 0:
                result = max(result, value + linear(end, start + P, 2))
    return result


def boundary(x, t, j, N):
    """All selected pair completions, including endpoint tangencies."""
    offset = N + 2 * (t - j)
    pts = [4 * i for i in range(x)] + [offset + 4 * i for i in range(46 - x)]
    return [
        (a, b, (4 * t + offset - a - b) % (2 * N)) for a, b in combinations(pts, 2)
    ], set(pts)


def integers():
    # At a period with an extra internal triple the specified record
    # cannot occur. Check extra tangents directly with the forward DP.
    tested = tangents = 0
    least = 10**9
    with TABLE.open(encoding="ascii") as stream:
        for row in csv.DictReader(stream):
            x, t, j = (int(row[key]) for key in ("x", "t", "j"))
            m = CASES[x, t][2]
            demand, _, _, ta, tb = pencils62.counts(x, t, j)
            fees = dict(tuple(map(int, v.split("="))) for v in row["fees"].split())
            for N in map(int, row["periods"].split()):
                d = N - 1 + 2 * (t - j)
                if not 4 * (x - 1) < d < 2 * (N - 1) - 4 * (45 - x):
                    continue
                old, A = boundary(x, t, j, N)
                new, B = boundary(x, t, j, N - 1)
                pairs = [p for (_, _, r), p in zip(old, new, strict=True) if r not in A]
                if any(r in B and r not in (a, b) for a, b, r in pairs):
                    continue
                tested += 1
                if not any(r in (a, b) for a, b, r in pairs):
                    continue
                tangents += 1
                cost = pencils62.arcs(
                    2 * (N - 1), [tuple(sorted(p)) for p in pairs], fees
                )
                gap = 1000 * (demand - ta - tb - 23 * (m - 46)) - sum(fees.values())
                gap -= (62 - m) * cost
                check(gap > 0, x, t, j, N, gap)
                least = min(least, gap)
    check((tested, tangents) == (1880, 80))
    print("PASS extra tangents at integer periods", tested, tangents, least)


def verify():
    seen = set()
    least = 10**9
    with TABLE.open(encoding="ascii") as stream:
        for row in csv.DictReader(stream):
            x, t, j = (int(row[key]) for key in ("x", "t", "j"))
            first, last, top = CASES[x, t]
            check(first <= j <= last)
            for N in map(int, row["periods"].split()):
                key = (x, t, j, N)
                check(key not in seen)
                seen.add(key)
                demand, triples = entries(x, t, j, N)
                weights = [1000] * len(triples)
                for entry in row["fees"].split():
                    i, fee = map(int, entry.split("="))
                    check(
                        0 <= i < len(weights) and weights[i] == 1000 and 0 < fee <= 1000
                    )
                    weights[i] -= fee
                cost = price(2 * N, triples, weights)
                for m in range(46, top + 1):
                    gap = 1000 * (demand - len(weights) - 23 * (m - 46))
                    gap += sum(weights) - (62 - m) * cost
                    check(gap > 0, key, gap)
                    least = min(least, gap)
    for (x, t), (first, last, _) in CASES.items():
        for j in range(first, last + 1):
            cut = max(4 * (x - 1) - 2 * (t - j), 4 * (45 - x) + 2 * (t - j))
            for N in range(cut + 1, 220, 2):
                seen.remove((x, t, j, N))
    check(not seen)
    print("PASS reverse pencil charges, least gap in thousandths", least)


if __name__ == "__main__":
    integers()
    verify()
