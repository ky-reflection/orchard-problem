"""Finite secondary packing and double mark prices. See packing67.md."""

from itertools import combinations, product
from math import comb

import audit72 as audit
import circle68
import double68
import exclusive68 as ex
from audit_120 import check


def slack(n, m, seq):
    q = len(seq)
    k = n - m
    check(9 * k <= 13 * m)
    return (
        9 * comb(q, 2)
        - sum(i // m for i in range(9 * q))
        - sum(i // k for i in range(sum(seq) - 9 * q))
    )


def prefixes(n, m, top):
    # A prefix of fourteen rows of size >=23 already violates packing.
    check(slack(n, m, (23,) * 14) < 0)

    def visit(seq, last):
        room = slack(n, m, seq)
        if room < 0:
            return
        yield seq, room
        for a in range(23, last + 1):
            yield from visit((*seq, a), min(a, n - m - seq[0] + 27) if seq else a)

    yield from visit((), top)


def primary(charges):
    check(audit.K(67, 43) == 1389 and not any(audit.path.full(67, 43)))
    check(ex.LIMITS[67, 43] == (360, 190))
    check(max(M for M, t, g in ex.exceptions(67, 43)) == 426)
    for M in (420, 426):
        check(ex.cap(43, 35, 190, M, 231) <= M)
    check(
        {(kind, label) for j in (42, 43) for kind, label, M, t, g in ex.models(j, 420)}
        == {("rank", t) for t in (62, 63, 64)}
        | {("split", (26, 17)), ("split", (25, 18)), ("split", (24, 19))}
    )
    for t in (62, 63, 64):
        for z in range(2, 41):
            for e in range(3, 40):
                if abs(3 * z - t) <= 3 and abs(z - e) >= 3:
                    check(0 < abs(z + 2 * e - t) < 43)
    # At equality in the flex spacing bound a path endpoint of the
    # allowed interval must be a flex, forcing extra PPP triples.
    for N, L in [(26, 17), (25, 18), (24, 19)]:
        check(3 * (L - 3) <= 2 * N)
        if 3 * (L - 3) == 2 * N:
            for i in (1, L - 2):
                extra = sum(
                    (sum(row) - 3 * i) % N == 0 for row in combinations(range(L), 3)
                )
                check((N - 2) // 2 * L + extra > 231)
    fee = [0] * 32
    for j in range(10, 41):
        gain = 6 * ((j * j + 3) // 12) - 12 * j + 66
        for w in range(j - 9, 32):
            fee[w] = max(fee[w], fee[w - j + 9] + gain)
    check(max(fee) == 384)
    prices = []
    for i in (1, 2):
        prices.append(
            max(
                charges(67, 43, 1389)[2 * i] + 16 * 6,
                16 * (420 + 9) - 4 * i * 32,
                16 * (384 + 9),
            )
        )
    check(prices == [6760, 6608])
    return prices


def packing(n, m, top, demand, charges, den, table):
    check(charges(n, 22, audit.path.pure(22))[5] == 0)
    full = {s: charges(n, s, audit.path.pure(s))[3:6:2] for s in range(23, top + 1)}
    ordinary = charges(n, m, audit.K(n, m))[3:6:2]
    if n == 67:
        ordinary = primary(charges)
    if (n, m) != (63, 38):
        circle68.high_line(den, table, demand, n)
        circle68.circles()
        cheap = {
            s: circle68.proper(s, S, n)
            for s, S in [(23, 34), (24, 39), (25, 45), (26, 49)]
        }
    count = 0
    other = set()
    for seq, room in prefixes(n, m, top):
        count += 1
        gross = ordinary[1] + sum(full[s][1] for s in seq)
        if gross < demand(n)[5]:
            continue
        check((n, m) != (63, 38) and gross < demand(n)[5] + 1600)
        for flags in product(*((False, True) if s in cheap else (False,) for s in seq)):
            loss = comb(sum(flags), 2)
            if loss > room:
                continue
            bills = [
                full[s] if flag or s not in cheap else cheap[s]
                for s, flag in zip(seq, flags)
            ]
            if ordinary[1] + sum(p[1] for p in bills) < demand(n)[5]:
                continue
            # A size-22 row would already contradict balanced packing.
            check(slack(n, m, (*seq, 22)) < loss)
            check(ordinary[0] + sum(p[0] for p in bills) < demand(n)[3])
            other.add(seq)
    if n == 67:
        check(other == {(27, 24, 24, 24, 23)})
    print("PASS secondary packing", n, m, count, "prefixes including empty")


def verify(n, m, demand, charges, exclude, den, table):
    top = {(63, 38): 26, (63, 39): 27, (67, 43): 28}[n, m]
    packing(n, m, top, demand, charges, den, table)
    k = n - m
    U = min(audit.K(n, m), audit.path.pure(m)) // 6
    for a in range(top + 1, k + 10):
        if (n, m, a) in ex.DOUBLE_TARGETS:
            check(k - a + 27 <= 19)
            best = ex.bound(n, m, a)
            check(best == ex.DOUBLE_TARGETS[n, m, a] and best + 24 < double68.demand(n))
        elif (n, m, a) in ex.TARGETS:
            ex.verify(n, m, a, demand)
        else:
            check(exclude(n, m, a, min(k - a + 27, a), 0, U))
