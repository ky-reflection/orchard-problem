"""Secondary curves against 41-point splits. See companions61.md."""

from itertools import combinations
from math import comb, gcd

import common61 as c
import deletion64
import ovalchords61
import pivots62
from audit_120 import check
from pair_profile import sites

PRIMARY = {24: 1366, 25: 1348, 26: 1324}
LIGHT = {22: 7, 23: 28, 24: 49, 25: 94, 26: 129}


def test(kind, t, pts, m, cap, marks=6):
    low = next(
        (
            v
            for v in range(21, len(pts) + 1)
            if c.price(v, c.tiers61.width(v)) + 17 * marks > cap
        ),
        len(pts) + 1,
    )
    for box, j in c.outer64.corners(pts, low):

        def count(seq):
            if kind == "rank":
                return pivots62.path(m, t, seq)
            if kind == "split":
                return pivots62.split(t, seq)
            if kind == "two":
                return len({h for i, j, h in seq if j - i == 4})
            return marks

        upper = min(marks, count(box))
        for v in range(len(box), low - 1, -1):
            if c.price(v, j) + 17 * upper <= cap:
                break
            for omit in combinations(box, len(box) - v):
                B = box.difference(omit)
                if sum(len(set(col)) for col in zip(*B)) != j:
                    continue
                degree = {
                    z: sum(
                        (z[0] + a, z[1] + b, z[2] + e) in B
                        for a, b, e in c.c.boxes.MOVES
                    )
                    for z in B
                }
                J = 3 * v - sum(degree.values()) // 2
                five = [z for z in B if degree[z] == 5]
                paid = c.price(v, J) + 17 * min(upper, count(five), len(five))
                check(paid <= cap, m, kind, t, v, J, paid, cap)


def primary():
    for k, t, pts in c.c.boxes.domains(41, pairs=False):
        if k != "split" or t[1] not in PRIMARY:
            continue
        x, N, e = t
        check(3 * (x - 3) < 2 * N)
        test(k, t, pts, 41, PRIMARY[N], 2)
        for vs in c.cross61.sums(len(pts), 21):
            check(sum(c.price(v, c.tiers61.width(v)) for v in vs) + 102 <= PRIMARY[N])
    print("PASS primary prices", PRIMARY, flush=True)


def light(m, cap):
    for k, t, pts in c.c.boxes.domains(m, pairs=False):
        if k == "circle":
            continue
        if k == "rank" and 2 * t > 3 * m - 3:
            continue
        if k == "rank" and cap < LIGHT[m]:
            rows = deletion64.ranks(m, t)
            if deletion64.surviving(m, rows) > 2:
                continue
            if m == 23 and t >= 32:
                continue
        if k == "split" and m == 23 and t[0] == 8:
            continue
        test(k, t, pts, m, cap, 0 if k == "separate" else 6)
    for x in range(8, m - 3):
        for t in range((m + x - 3) // 2 + 1):
            test("two", (x, t), sites(x, m - x, 1, t), m, cap)
    for a in range(2, (m - 6) // 3 + 1):
        for b in range(a, (m - 6 - a) // 2 + 1):
            for t in range(m):
                pts = [
                    (i, j, t - i - j)
                    for i in range(a)
                    for j in range(b)
                    if 0 <= t - i - j < m - 6 - a - b
                ]
                test("three", t, pts, m, cap, 0)
    print("PASS smaller price", m, cap, flush=True)


def multiple():
    # Complete mixed strips. See common61.small for the lifted width cutoff.
    for n, cap in [(11, 17), (12, 49), (13, 122)]:
        v = n * (n - 5) // 2
        last = 9 + (24 * v - 66) // 51
        check(last < 4 * n)
        cells = [
            (q, q + d, -2 * q - d)
            for q in range((last - 1) // 2)
            for d in range(3, n - 2)
        ]
        for b, j in c.outer64.corners(cells, 21):
            check(c.price(min(v, len(b)), j) + 102 <= cap)
    # With 24 vertices and width 17 the induced graph has no degree five.
    for a in range(2, 6):
        for b in range(a, (17 - a) // 2 + 1):
            for t in range(17):
                pts = {
                    (i, h, t - i - h)
                    for i in range(a)
                    for h in range(b)
                    if 0 <= t - i - h < 17 - a - b
                }
                check(len(pts) <= 24)
                if len(pts) == 24:
                    check(c.c.boxes.degrees(pts)[5] == 0)
    for m, limit, cap in ((23, 41, 17), (24, 41, 49), (26, 53, 122)):
        check(c.ex.audit.labels.capacities(m, m - 1)[-1] <= limit)
        for vs in c.cross61.sums(limit, 21):
            amount = sum(c.price(v, c.tiers61.width(v)) for v in vs) + 102
            if 24 in vs:
                amount -= 51
            check(amount <= cap, vs)
    print("PASS strips and several pieces")


def hits(rows, n, limit, budget=9):
    """All fixed-size deletions leaving at most limit triples."""
    masks = [sum(1 << j for j, r in enumerate(rows) if i in r) for i in range(n)]

    def visit(live, free, removed):
        left = budget - len(removed)
        if not left:
            if live.bit_count() <= limit:
                yield set(removed)
            return
        ranks = sorted(((live & masks[i]).bit_count(), i) for i in free)
        while (
            len(ranks) >= left
            and live.bit_count() - sum(z for z, _ in ranks[-left:]) <= limit
        ):
            _, i = ranks.pop()
            yield from visit(live & ~masks[i], [x for _, x in ranks], removed + [i])

    yield from visit((1 << len(rows)) - 1, range(n), [])


def two_circles():
    rows = [r for r in combinations(range(22), 3) if sum(r) % 22 == 0]
    check(deletion64.surviving(22, rows, budget=8) > 9)
    count = 0
    for H in hits(rows, 22, 9):
        if sum(H) % 22:
            continue
        outside = [r for r in rows if H.isdisjoint(r)]
        for subset in combinations(outside, len(outside) - 1):
            check(len(set().union(*subset)) > 9)
        count += 1
    check(count == 60)
    print("PASS two 22-circles", count)


def four():
    F = c.packs62.load
    check(F(41, 36) + F(20, 57) == 54 < F(41, 35) + F(20, 58))
    for e in (0, 1):
        rows = deletion64.split(15, 8, e)
        for H in hits(rows, 23, 2):
            check(sum(i >= 15 for i in H) % 2 == 0)
    for t in (32, 33):
        rows = deletion64.ranks(23, t)
        sets = list(hits(rows, 23, 2))
        check(len(sets) == (4 if t == 32 else 1))
        for H in sets:
            Y = set(range(23)) - H
            exterior = [r for r in rows if Y.issuperset(r)]
            check(len(exterior) == 2)
            touched = set().union(*exterior)
            for U in combinations(Y, 9):
                if touched.issubset(U):
                    d = gcd(sum(H) - 3 * t, sum(U) - 3 * t)
                    # The order exceeds 23. If it divides d, all sums
                    # congruent modulo d are triples as well.
                    check(
                        d > 0
                        and (
                            d <= 23
                            or sum((sum(r) - t) % d == 0 for r in combinations(Y, 3))
                            > 2
                        )
                    )
    print("PASS disjoint nine-point intersections")


def packing(N, seq=(), bill=0, full=False):
    q = len(seq)
    F = c.packs62.load
    if F(41, 9 * q) + F(20, sum(seq) - 9 * q) > 9 * comb(q, 2):
        return -1
    if N == 24 and seq == (24, 23, 23, 23):
        bill -= 28 - 17
    best = bill
    for a in range(22, 1 + (seq[-1] if seq else 26)):
        cost = 122 if N == 24 and a == 26 else LIGHT[a]
        best = max(best, packing(N, seq + (a,), bill + cost, full))
        if N == 26 and a == 22 and not full:
            best = max(best, packing(N, seq + (a,), bill + 21, True))
    return best


def joint():
    demand = c.local()
    for N, expected in ((24, 122), (25, 133), (26, 136)):
        check(
            max(v for (n, _), v in ovalchords61.LIMIT.items() if n == N)
            == {24: 2, 25: 7, 26: 9}[N]
        )
        cost = packing(N)
        check(cost == expected and PRIMARY[N] + cost < 4 * demand)
        print(
            "PASS secondary packing",
            N,
            cost,
            "gap",
            demand - (PRIMARY[N] + cost) * c.F(1, 4),
        )


def verify():
    primary()
    light(23, 17)
    light(24, 49)
    light(26, 122)
    multiple()
    two_circles()
    four()
    joint()


if __name__ == "__main__":
    verify()
