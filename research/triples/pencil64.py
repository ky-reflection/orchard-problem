"""Rooted pencil orders on shared 27-circle subsets. See pencil64.md."""

from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb, isqrt

import boundary60 as boundary
from audit_120 import check

# Mandatory centres for a sum-zero circle above 82 quarter units.
FORCED = {
    (0, 9, 18),
    (1, 7, 19),
    (1, 10, 16),
    (10, 19, 25),
    (2, 8, 17),
    (8, 20, 26),
    (11, 17, 26),
}


def centres(kind, z, sites):
    check(kind == "circle" and z[0] == 27, kind, z)
    if z[1] == 0:
        triples = {
            tuple(sorted((9 * i - d) % 27 for i, d in enumerate(p))) for p in sites
        }
        check(FORCED <= triples)


def two_pieces():
    # At v=30, j=19 only a full 6 by 6 by 7 section fits,
    # and it has no degree-five sites. An edge loss raises j.
    for a in range(2, 7):
        for b in range(a, (19 - a) // 2 + 1):
            for t in range(19):
                sites = {
                    (i, j, t - i - j)
                    for i in range(a)
                    for j in range(b)
                    if 0 <= t - i - j < 19 - a - b
                }
                if len(sites) >= 30:
                    check(len(sites) == 30 and (a, b) == (6, 6))
                    check(max(boundary.shapes(tuple(sites), 19, 6, 0)) <= 0)
    for v in range(30, 36):
        for w in range(v, 66 - v):
            j, k = (isqrt(12 * x - 4) + 1 for x in (v, w))
            if v + w > 64 and v + w + j + k + 6 > 109:
                continue
            # A positive 30-site piece must have at least twenty chains.
            amount = 24 * (v + w) - 54 * (max(j, 20) + max(k, 20) - 18) - 336 + 60
            check(amount <= 82, v, w, amount)


def cyclic(word):
    return min(w[i:] + w[:i] for w in (word, word[::-1]) for i in range(len(w)))


def blocks(row, r, x, n):
    groups = defaultdict(list)
    for y in row:
        if x == y:
            continue
        d = (x + 2 * y - r) % (2 * n)
        groups[min(d, 2 * n - d)].append(y)
    return [groups[key] for key in sorted(groups)]


@cache
def profile(row, r, n):
    pencils = {x: blocks(row, r, x, n) for x in row}
    color = {x: cyclic(tuple(map(len, groups))) for x, groups in pencils.items()}
    if len(row) == 9:
        check(n == 27)
        # Count mandatory centres by intrinsic triple type.
        hits = defaultdict(int)
        total = defaultdict(int)
        for t in combinations(row, 3):
            if sum(t) % 27 == r:
                key = tuple(sorted(color[x] for x in t))
                total[key] += 1
                if r == 0 and t in FORCED:
                    hits[key] += 1
        return total, hits

    def rooted(x, y):
        groups = pencils[x]
        i = groups.index([y])
        word = tuple(
            tuple(sorted(color[z] for z in g)) for g in groups[i:] + groups[:i]
        )
        return min(word, word[:1] + word[:0:-1])

    missing, tangent = set(), set()
    for x, y in combinations(row, 2):
        z = (r - x - y) % n
        if z in row and z not in (x, y):
            continue
        key = tuple(sorted((rooted(x, y), rooted(y, x))))
        (tangent if z in row else missing).add(key)
    return missing, tangent


def overlap(k):
    p = comb(k, 2)
    candidates = defaultdict(list)
    for n, r in ((27, 0), (27, 1), (26, 0), (25, 0)):
        for row in boundary.circle68.shared(n, r, k, p - k)[1]:
            T = sum(sum(t) % n == r for t in combinations(row, 3))
            B = sum((r - 2 * x) % n in row and 3 * x % n != r for x in row)
            if 3 * T + B >= p - k:
                check(n == 27 or 3 * T + 2 * B < p)
                candidates[T].append((row, r, n, B))
    count = {25: 0, 26: 0, 27: 0}
    for T, group in candidates.items():
        for row, r, n, B in group:
            if 3 * T + 2 * B < p:
                continue
            for other, s, m, D in group:
                if 3 * T + B + D < p:
                    continue
                count[m] += 1
                a, b = profile(row, r, n)
                c, d = profile(other, s, m)
                if k < 9:
                    # Each missing pair needs a tangent of the same rooted type.
                    check(not (a <= d and c <= b), row, other)
                else:
                    # A shared triple forced on both sides would extend to
                    # consecutive indices, impossible in one residue class.
                    check(r == 0 and len({x % 3 for x in row}) == 1)
                    check(
                        a != c or any(b[key] + d[key] > a[key] for key in a), row, other
                    )
    expected = {7: [1080, 2592, 7245], 8: [1860, 2052, 3150], 9: [0, 0, 38]}
    check(list(count.values()) == expected[k], count)
    print("PASS incompatible pencils", k, count)


def restrict60(need):
    # Even indices are expensive 27 or full 26/25. All their pairs
    # have intersection <= 6. Odd indices pay the lower rate.
    rates = [(27, 132), (27, 82), (26, 54), (26, 40), (25, 22), (25, 8)]
    todo = [()]
    survivors = []
    gross = 0
    while todo:
        row = todo.pop()
        sizes = [rates[i][0] for i in row]
        if boundary.load(60, sum(sizes)) > 9 * comb(len(row), 2):
            continue
        gross = max(gross, sum(rates[i - i % 2][1] for i in row))
        if len(row) < 19:
            todo.extend(row + (i,) for i in range(row[-1] if row else 0, 6))
        cost = sum(rates[i][1] for i in row)
        if cost < 4 * need:
            continue
        a = [rates[i][0] for i in row if i % 2 == 0]
        b = [rates[i][0] for i in row if i % 2 == 1]
        if any(
            boundary.load(60, sum(a[:h]) + sum(b[:j])) + 3 * comb(h, 2)
            > 9 * comb(h + j, 2)
            for h in range(len(a) + 1)
            for j in range(len(b) + 1)
        ):
            continue
        survivors.append(cost)
        high, low, ordinary = row.count(0), row.count(1), row.count(3)
        check(high <= 2 and high + low >= 1, row)
        if high == 0:
            check(low >= 3, row)
        if low == 0:
            check(ordinary >= {1: 5, 2: 2}[high], row)
    check(gross == 660 and gross < 4 * (need + 80))
    check(len(survivors) == 35 and max(survivors) == 460)
    print("PASS restrictions at 60 27", len(survivors), "patterns", max(survivors) // 4)


def verify():
    x, e = boundary.local()
    need = 64 * 63 - 60 * (2 + x + 4 * e) + 12 * e
    check(need == boundary.F(61965, 362))
    boundary.multiple()
    two_pieces()
    boundary.scan(27, centres)
    for k in (7, 8, 9):
        overlap(k)
    restrict60(60 * 59 - 54 * (2 + x + 4 * e) + 12 * e)
    gross = net = 0
    for a in range(8):
        for b in range(23 - a):
            for c in range(23 - a - b):
                sizes = [27] * a + [26] * b + [25] * c
                slack = [
                    9 * comb(q, 2) - boundary.load(64, sum(sizes[:q]))
                    for q in range(1, len(sizes) + 1)
                ]
                if min(slack, default=0) < 0:
                    continue
                cost = 132 * a + 54 * b + 22 * c
                gross = max(gross, cost)
                for h in range(a + 1):
                    if all(3 * comb(min(q, h), 2) <= s for q, s in enumerate(slack, 1)):
                        net = max(net, cost - 50 * (a - h))
    check(boundary.load(64, 8 * 27) > 9 * comb(8, 2))
    check((gross, net) == (924, 674))
    check(gross < 4 * (need + 70) and net < 4 * need, gross, net)
    print(
        "PASS pencil 64 27",
        boundary.F(gross, 4),
        boundary.F(net, 4),
        need,
        "gap",
        need - boundary.F(net, 4),
    )


if __name__ == "__main__":
    verify()
