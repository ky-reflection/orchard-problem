"""Charge on a 47-point primary and its secondary curves at 66."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt

import audit72 as audit
import audit_segment
import circle68
import exclusive68 as ex
import half66
import middle60
import packing67
from audit_120 import check
from side_boxes_audit import masks


def chord_limits():
    # 2(u+w) + unused internal pairs <=557; at least 524-u+2w
    # exact primary chords must therefore be supplied by exterior points.
    check(audit.K(66, 47) == 3 * 557 and comb(47, 2) - 557 == 524)
    counts = audit_segment.triples(47)
    for t in range(66, 70):
        u = counts[t]
        tangents = sum(0 <= t - 2 * i < 47 and 3 * i != t for i in range(47))
        B = middle60.combined(t - 46, 92 - t, 19) + tangents
        check(B + u - 524 <= 17)
        # Any charged primary mark takes one of the available tangencies.
        for q in range(47, 139 - t):
            actual = sum(counts[s] for s in range(t % q, 139, q))
            B = 19 * ((q + 45) // 8)
            check(all(524 - actual + 2 * w > B for w in range(8, 279 - actual)))
        for z in range(2, 45):
            for e in range(3, 44):
                if abs(3 * z - t) <= 3 and abs(z - e) >= 3:
                    check(0 < abs(z + 2 * e - t) < 47)
    for N in range(25, 29):
        length = 47 - N
        opts = list(middle60.options(N, length, 1))
        for h in (0, 1):
            u = sum((h - a - b) % N < length for a, b in combinations(range(N), 2))
            # No PPP triple: closure would already spend too many triples.
            check(
                u
                + min(
                    sum(sum(v) % N == r for v in combinations(range(length), 3))
                    for r in range(N)
                )
                > 278
            )
            for w in range(279 - u):
                B = 524 - u + 2 * w
                PP = comb(length, 2) - (557 - 2 * u - 2 * w)
                if B > 19 * max(p + q for p, q, d in opts):
                    continue
                if B + PP > 19 * max(2 * p + q for p, q, d in opts):
                    continue
                check((N == 27 and w <= 5) or (N == 28 and w <= 9), N, h, w)
    check(all(3 * (47 - N - 3) < 2 * N for N in (27, 28, 29)))


def primary():
    check(not any(audit.path.full(66, 47)))
    check(audit.path.circle(66) == 34 and ex.LIMITS[66, 47] == (540, 210))
    models = list(ex.models(47, 540))
    check(
        {(M, t, g) for _, _, M, t, g in models}
        == {r for r in ex.exceptions(66, 47) if r[0] > 540}
    )
    check(max(M for _, _, M, t, g in models) == 582)
    check(min(g for _, _, M, t, g in models) >= 585)
    check(min(g for _, _, M, t, g in models if M > 564) >= 594)
    check(
        {(k, z) for k, z, M, t, g in models if M > 564}
        == {("rank", t) for t in range(66, 73)}
        | {("split", (N, 47 - N)) for N in range(25, 30)}
    )
    check(
        {(k, z) for k, z, M, t, g in models if M > 570}
        == {("rank", t) for t in range(66, 73)}
        | {("split", (N, 47 - N)) for N in range(26, 29)}
    )
    for M in (564, 570, 576, 582):
        check(ex.cap(47, 34, 210, M, 278) <= M)
    check(ex.cap(47, 34, 210, 540, 255) <= 540)
    chord_limits()


def small(demand, charges, den, table):
    circle68.high_line(den, table, demand, 66)
    circle68.circles()
    check(charges(66, 47, 1671)[2] == 571 * 16)
    fee = [0] * 33
    for j in range(10, 42):
        gain = 6 * ((j * j + 3) // 12) - 12 * j + 66
        for w in range(j - 9, 33):
            fee[w] = max(fee[w], fee[w - j + 9] + gain)
    check(max(fee) + 9 < 575 and 576 + 9 - 33 / 4 < 577)
    check(max(582 + 6, 576 + 9) == 588)
    prices = {a: charges(66, a, audit.path.pure(a)) for a in range(22, 29)}
    check(prices[22][5] == 0)
    check(
        charges(66, 47, 1671)[5] + max(v[5] for v in prices.values())
        < demand(66)[5] + 1600
    )
    for a in range(25, 29):
        check(66 - 47 - a + 27 < 22)
    check(588 * 16 + prices[25][1] < demand(66)[1])
    # Small secondary prefixes, retaining size 22 in the count.
    check(packing67.slack(66, 47, (22,) * 7) < 0)
    proper = {s: circle68.proper(s, S, 66)[0] for s, S in ((23, 34), (24, 39))}
    for q in range(7):
        for row in combinations_with_replacement(range(22, 25), q):
            if any(packing67.slack(66, 47, row[-j:]) < 0 for j in range(1, q + 1)):
                continue
            check(
                charges(66, 47, 1671)[5] + sum(prices[s][5] for s in row)
                < demand(66)[5] + 1600
            )
            for b in range(row.count(23) + 1):
                for c in range(row.count(24) + 1):
                    if any(
                        comb(b + c, 2) > packing67.slack(66, 47, row[-j:])
                        for j in range(row.count(23) + row.count(24), q + 1)
                        if j
                    ):
                        continue
                    # A full 24-set needs at least 9 exterior triples.
                    main = 575 if c else 577
                    extra = (
                        row.count(22) * prices[22][3]
                        + b * prices[23][3]
                        + c * prices[24][3]
                        + (row.count(23) - b) * proper[23]
                        + (row.count(24) - c) * proper[24]
                    )
                    check(main * 16 + extra < demand(66)[3], row, b, c, main, extra)
    check(comb(15, 2) - 15 - 9 * 7 == 27)
    print("PASS small secondaries at 66,47")


def many_outside(rows, limit):
    # Can nine vertices hit all but limit-1 triples?
    def visit(T, choices, r):
        if len(T) < limit:
            return False
        if not r:
            return True
        degrees = Counter(x for t in T for x in t)
        order = sorted(choices, key=lambda x: -degrees[x])
        for i, x in enumerate(order):
            if len(T) - sum(degrees[y] for y in order[i : i + r]) >= limit:
                return True
            if not visit([t for t in T if x not in t], order[i + 1 :], r - 1):
                return False
        return True

    return visit(rows, range(28), 9)


def marked_boxes(cells, upper, critical=False):
    if len(cells) < 40:
        return
    A, B, C = sorted(
        ([(w, q) for w, q in masks(col) if q.bit_count() >= 40] for col in zip(*cells)),
        key=len,
    )
    for a, X in A:
        for b, Y in B:
            if (X & Y).bit_count() < 40:
                continue
            for c, Z in C:
                mask = X & Y & Z
                v = mask.bit_count()
                J = a + b + c
                if v < 2 * J - 4:
                    continue
                check(6 * v - 12 * J + 66 <= upper)
                box = [p for i, p in enumerate(cells) if mask >> i & 1]
                # For an upper cap of 48, D>=42 leaves at most one
                # omission and does not permit an additional chain.
                for size in range(2 * J - 4, v + 1):
                    D = 6 * size - 12 * J + 66
                    if critical and D != 54:
                        continue
                    check(
                        D >= 42
                        and size >= 40
                        and (critical or size == v or size == v - 1)
                    )
                    for sub in combinations(box, size):
                        deg = ex.boxes.degrees(set(sub))
                        if sum(k * w for k, w in deg.items()) != 6 * size - 2 * J:
                            continue
                        if critical:
                            # Split (18,10): the pseudoline ranks at all
                            # possible mark sites span less than four steps.
                            sites = [
                                p[0]
                                for p in sub
                                if sum(
                                    tuple(x + y for x, y in zip(p, w)) in sub
                                    for w in ex.boxes.MOVES
                                )
                                == 5
                            ]
                            check(max(sites) - min(sites) + 2 < 18 // 3)
                        else:
                            check(deg[5] <= (5 if D == 42 else 3))


def secondary():
    # At h<=26 a total above 36 needs an actual piece above 36.
    for a, S in [(27, 56), (28, 60)]:
        check(ex.LIMITS[66, a][1] == S)
        check(ex.cap(a, 26, S, 36, 117) <= 36)
        check(audit.labels.capacities(a, 26)[-1] <= 60)
        for M, t, g in ex.exceptions(66, a):
            if M > 54:
                check((a, M, t, g) == (28, 66, 117, 0))
    check(audit.path.pure(28) // 6 == 117)
    check(ex.cap(28, 27, 60, 54, 117) <= 54)
    check(
        ex.side_boxes.bound(27)[0] <= 54 * 16 and ex.side_boxes.bound(28)[0] <= 66 * 16
    )
    check(all(audit.path.full(66, a)[4] <= 36 * 16 for a in (27, 28)))
    check(all(6 * v - 12 * (isqrt(12 * v - 4) + 1) + 66 < 42 for v in range(8, 40)))
    # Nonpair models. Keep length 28 distinct from all shorter paths.
    for m in (26, 27, 28):
        for k, z, c in ex.boxes.domains(m):
            if k == "pair":
                continue
            if k == "circle" and z[0] > 26:
                continue
            if k in ("rank", "split") and m == 28:
                if k == "rank" and 38 <= z <= 43:
                    for pivot in range(2, 26):
                        for e in range(3, 25):
                            if abs(3 * pivot - z) <= 3 and abs(pivot - e) >= 3:
                                check(0 < abs(pivot + 2 * e - z) < 28)
                    rows = [v for v in combinations(range(28), 3) if sum(v) == z]
                    check(many_outside(rows, 10) and ex.price(tuple(c), 36) <= 54)
                    continue
                if k == "split" and 16 <= z[1] <= 18:
                    N = z[1]
                    check(3 * (28 - N - 3) < 2 * N)
                    for h in (0, 1):
                        rows = [
                            (a, b, N + i)
                            for a, b in combinations(range(N), 2)
                            if (i := (h - a - b) % N) < 28 - N
                        ]
                        check(many_outside(rows, 8 if N == 18 else 10))
                    check(ex.price(tuple(c), 36) <= 54)
                    if N == 18:
                        marked_boxes(c, 54, True)
                    continue
            marked_boxes(c, 42 if m == 27 else 48)
    # AAB paths may be padded in the second coordinate.
    for x in range(8, 25):
        bysum = defaultdict(list)
        for a, b in combinations(range(1, x - 1), 2):
            if b - a >= 3:
                for i in range(1, 27 - x):
                    bysum[a + b + i].append((a, b, i))
        for c in bysum.values():
            marked_boxes(c, 48)
    # ABC paths have at most 40 sites at a fixed sum.
    for x in range(4, 10):
        for y in range(x, (28 - x) // 2 + 1):
            z = 28 - x - y
            bysum = defaultdict(list)
            for i in range(1, x - 1):
                for j in range(1, y - 1):
                    for k in range(1, z - 1):
                        bysum[i + j + k].append((i, j, k))
            for c in bysum.values():
                marked_boxes(c, 42)


def verify(demand, charges, den, table):
    half66.verify()
    primary()
    small(demand, charges, den, table)
    secondary()
    # Units of one half. Marks cost 5 in this scale.
    check(ex.side_boxes.bound(26)[0] == 36 * 16)
    check(66 - 47 - 26 + 27 == 20)
    # At a full 28-circle d<=559, so u<=255. A 27-circle
    # is also impossible on all supports costing more than 564.
    R = 38 * 46 + 19 * 18 + 60 - 38 * 19 - 5
    check((R - 2 * (comb(19, 2) - 19)) // 2 == 559 and (559 + 9 * 23) // 3 == 255)
    check(R - 2 * (comb(18, 2) - 18) < 2 * 594)
    totals = [
        2 * (540 + 66) + 5 * 12,
        2 * (564 + 54) + 5 * 12,
        2 * (570 + 48) + 5 * 10,
        2 * (570 + 54) + 5 * 8,
        2 * (582 + 36) + 5 * 10,
        2 * (582 + 42) + 5 * 9,
        2 * (582 + 48) + 5 * 7,
        2 * (582 + 54) + 5 * 4,
    ]
    check(max(totals) == 1296)
    print("PASS chords at 66,47", max(totals) // 2)
