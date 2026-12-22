"""Restrictions on the middle populations at 68. See tracks68.md."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb

import audit72 as audit
import audit_segment
import circle68
import exclusive68
import polyfan_flex_boxes as boxes
import fan_labels_dense_audit as dense
import half66
import middle60
import oval_ends
import polyfan_rim as rim
import polyfan_side as side
from audit_120 import check
from pair_profile import Profile, sites


def need(total, n=68):
    missing = comb(49, 2) - 3 * total
    ell, f = n - 49, audit.defect(n)
    return max(
        missing - f + ((ell + 1) // 2 if n % 2 == 0 else 0),
        (missing + ell * (50 - ell) - f + 2) // 3,
    )


@cache
def spare(t, q):
    # Each smooth spare has a distinct residue if it supplies any pair.
    counts = Counter((t - i - j) % q for i, j in combinations(range(49), 2))
    return sorted((v for z, v in counts.items() if z >= 49), reverse=True)


def segments(m, n=68):
    k, f = n - m, audit.defect(n)
    triples = audit_segment.triples(49)
    check(need(0, n) > (n - 49) * 24)
    double_gap = single_gap = 1000
    for q in range(49, 145):
        cap = (q + 45) // 8
        possible = [
            u for u in range(49, m + 1)
            if (n - u) * (2 * u - n + 1) - f <= 2 * k * cap
        ]
        if not possible:
            continue
        for t in range(min(q, 145 - q)):
            total = sum(triples[z] for z in range(t, 145, q))
            extra = sum(spare(t, q)[: max(possible) - 49])
            tangents = sum(
                (t - 2 * i) % q < 49 and (t - 2 * i) % q != i for i in range(49)
            )
            # Keep the repeated site at each marked tangent, threshold four.
            bound = extra + min(k * cap, (k * (q + 39) + tangents) // 8)
            gap = need(total, n) - bound
            check(gap > 0, m, q, t, gap)
            double_gap = min(double_gap, gap)

    for t in range(73):
        required = need(triples[t], n)
        if required > (n - 49) * 24:
            continue
        c, d = t - 48, 96 - t
        check(0 < c <= d)
        # At q>96 all pair sums are distinct modulo q unless equal.
        extra = max(
            sum(spare(t, q)[: m - 49]) for q in range(145 - t, max(145 - t, 97) + 1)
        )
        tangents = sum(0 <= t - 2 * i < 49 and t != 3 * i for i in range(49))
        best = 0
        for h in range(d + 1):
            layers = middle60.layers(c, h) + middle60.layers(d, h)
            ordinary = max((2 * d + 1) // 5, min(13, 2 * h))
            for r in range(k + 1):
                separate = min(14 * r, sum(min(r, b) for b in layers))
                best = max(best, separate + (k - r) * ordinary)
        gap = required - extra - tangents - best
        check(gap > 0, m, t, gap)
        single_gap = min(single_gap, gap)
    return double_gap, single_gap


def closed(m, size, N, n=68):
    # Restoration test at group order 2N.
    for a in range(size, min(m, 2 * N) + 1):
        k, r = n - a, 2 * N - a
        if a * k - k * k - 9 * a - 3 * k + 13 + r * (2 * a - 2 * r - 3 * k - 3) <= 0:
            return True
    return False


def weight(b, s):
    return 6 * b - max(0, 4 * b - 2 * (2 * s - 67) + 1)


def splits(m):
    k = 68 - m
    margin = 10000
    for N in range(25, 36):
        x = 49 - N
        check(not closed(m, 49, N))
        tau = min(sum((2 * i + j) % N < x for i in range(N)) for j in range(2))
        missing = comb(49, 2) - 3 * ((N * x - tau) // 2)
        target = 2 * (missing + 19 * 31 - 64)
        choices = list(middle60.options(N, x, 1))
        ceiling = max(p + q for p, q, d in choices)
        bill = k * weight(ceiling, 49) + (m - 49) * weight(N // 2, 49)
        if N == 30:
            check(
                ceiling == 16
                and [(p, q, d) for p, q, d in choices if p + q == 16] == [(8, 8, 1)]
            )
            # The mixed tangent is at one of these six pseudoline positions.
            ends = {
                z
                for pair in oval_ends.endpoints(N, x, 8, 8, 1)
                for z, e in pair
                if not e
            }
            check(ends == {-3, -2, -1, 11, 12, 13})
            for sigma in range(2):
                check(
                    sum((2 * i + z - sigma) % N == 0 for z in ends for i in range(N))
                    <= 8
                )
            bill -= (k - 8) * (weight(16, 49) - weight(15, 49))
        if N in (27, 28):
            # Pay extra for incidences on the pseudoline.
            target += 8 * (x * (x - 1) + tau - 60 - x)
            best = max(weight(p + q, 49) + 8 * (2 * p + d) for p, q, d in choices)
            smooth = max(weight(N // 2, 49), weight(x // 2, 49) + 16 * (x // 2))
            bill = k * best + (m - 49) * smooth
        check(bill < target, m, N, bill, target)
        margin = min(margin, target - bill)
    return margin


class Prices(Profile):
    def path_prices(self, length, omit_sums):
        # A shorter two-path model fits by padding the second path.
        check(not omit_sums and length <= 48)
        dense.path_prices(min(51, self.m), self.limit, length)
        for u in range(52, self.m + 1):
            for x in range(8, u - 3):
                y = u - x
                for t in dense.windows(x, y):
                    if not dense.priced(sites(x, y, 1, t), self.limit):
                        reject_aab(self.m, x, y, t)
                        self.rejected += 1


def reject_aab(m, x, y, t):
    u = x + y
    check(52 <= u <= m <= 53 and x >= y)
    used = dense.completions(x, y)[1]
    for b, j in used:
        if b == 0:
            check(dense.impossible(68, m, x, y, 0, j, 1, t))
        if b == 2:
            check(dense.impossible(68, m, x, y, 1, t, 2, j))

    def possible(rows):
        # At every selected pivot use the actual number of internal partners.
        return (68 - u) + sum(
            max(1, 2 * u - 69 - sum(col)) for col in zip(*rows)
        ) <= 128

    # With BBB present the closed coset has order at most twice the
    # step order. Count entire congruence classes for both multiplicities.
    order = dense.lower_order(68, m, u)
    check(order >= 91)
    for b, j in used:
        if b != 3 or dense.impossible(68, m, x, y, 1, t, 3, j):
            continue
        for h in range(max(x, (order + 1) // 2), 3 * x + 1):
            rows = [
                v
                for (a, i), v in used.items()
                if a in (1, 3) and (i - (t if a == 1 else j)) % h == 0
            ]
            check(not possible(rows), m, x, y, t, j, h)

    # AAB alone. Infinite order is represented by the final value of h.
    for h in range(x + int(u == m), 3 * x + 1):
        rows = [v for (a, i), v in used.items() if a == 1 and (i - t) % h == 0]
        if not possible(rows):
            continue
        check(h <= x + 1 and h < u - 1)
        # A closed pseudoline grid would contain a BBB triple.
        check(len({sum(row) % h for row in combinations(range(y), 3)}) == h)
        total = sum(map(sum, rows)) // 6
        need = comb(u, 2) - 3 * total - 64 + (69 - u) // 2
        ceiling = max(
            p + q
            for p in range(y // 2 + 1)
            for q in range((h + 2) // 2 + 1)
            if not p or (3 * p + q <= h + 6 and 3 * p + 8 * q <= 2 * h + 29)
        )
        check(need > (68 - m) * ceiling + (m - u) * (u // 2), m, x, y, t, h)


# One class, pair cutoff, one piece, unmarked total, marked secondaries
# in halves, and maximum sum of (face length - 4) over nontriangles.
BOUNDS = {
    47: (200, 193, 582, 582, 234, 2),
    48: (210, 199, 624, 624, 186, 2),
    49: (210, 203, 624, 624, 150, 2),
    50: (210, 212, 624, 624, 126, 2),
    51: (210, 212, 630, 630, 90, 1),
    52: (210, 211, 630, 630, 66, 1),
    53: (216, 203, 630, 636, 45, 1),
}


def reserve():
    den, table = side.read(rim.TABLE, rim.COLUMNS)
    check(rim.COLUMNS[0] == (48, 3))
    x, e, a = (F(table[key][0], den[0]) for key in ("X", "E", "A"))
    check((x, e, a) == (F(-137, 48), F(261, 16), 35))
    for r in range(4, 14):
        cap = r * (89 - r) // 2
        room = (x + 4 * e) * comb(r, 2) + 4 * e * (r - 3) - 2 * r * a - 124
        check(room > 0)
        for v in range(8, cap + 1):
            j = min(w + (2 * v + w - 1) // w for w in range(2, r - 1))
            check(v * room > cap * max(0, 6 * v - 12 * j + 66))
    # Euler slack first pays unmatched claims on longer faces.
    opp, arctic, xext = (
        F(table[key][0], den[0]) for key in ("+opp", "+arctic", "+xext")
    )
    charges = {(0, 2): opp, (0, 1): arctic, (1, 0): xext}
    for length in (5, 6):
        worst = max(
            sum(
                charges.get((p, word[i - 1] + word[(i + 1) % length]), 0)
                for i, p in enumerate(word)
            )
            for word in product(range(2), repeat=length)
        )
        check(worst <= e * (length - 4))
    check(7 * max(charges.values()) <= 3 * e)
    return x, e


def large_oval(m):
    # At least 49 on the oval alone would give no internal triples.
    check(need(0) > 19 * 24)
    for N in range(36, 49):
        x = 49 - N
        mixed = (N * x - x + 1) // 2
        total = mixed + comb(x, 2) // 3
        if need(total) > 19 * 24:
            continue
        check(x >= 4)
        exterior = 68 - m
        check(need(total) > exterior * ((2 * N + 45) // 8) + (m - 49) * 24)
        best = max(p + q for p, q, d in middle60.options(N, x, 1))
        check(need(mixed) > exterior * best + (m - 49) * (N // 2))


def small_prices():
    # Extend the half66 boxes through size 22, including D = -12.
    for m in (21, 22):
        for kind, z, cells in boxes.domains(m):
            if kind == "pair":
                max_j = (z * (z - 5) // 2 + 13) // 2
                check(max_j < 4 * z)
                cells = [
                    (q, q + d, -2 * q - d)
                    for q in range((max_j - 1) // 2)
                    for d in range(3, z - 2)
                ]
            if len(cells) < 21:
                continue
            seen = set()
            todo = [frozenset(cells)]
            while todo:
                box = todo.pop()
                if box in seen:
                    continue
                seen.add(box)
                j = 0
                for i, col in enumerate(zip(*box)):
                    lo, hi = min(col), max(col)
                    j += hi - lo + 1
                    for a in (lo, hi):
                        child = frozenset(t for t in box if t[i] != a)
                        if len(child) >= 21 and child not in seen:
                            todo.append(child)
                for v in range(max(21, 2 * j - 13), len(box) + 1):
                    if kind == "pair" and v > z * (z - 5) // 2:
                        continue
                    for pts in combinations(box, v):
                        deg = boxes.degrees(set(pts))
                        edges = sum(a * b for a, b in deg.items()) // 2
                        amount = 2 * (12 * edges - 30 * v + 66) + 5 * min(6, deg[5])
                        # The same subset at the mark price 2.
                        check(amount - min(6, deg[5]) <= (0 if m == 21 else 12))
                        if amount <= 0:
                            continue
                        check(v >= 23 and amount <= (3 if m == 21 else 15))
                        if m == 21:
                            check(kind == "circle" and z[0] == 21 and z[1] % 3)
        cap = max(len(cells) for kind, z, cells in boxes.domains(m) if kind != "pair")
        check(max(cap, (m // 2) * (m // 2 - 5) // 2) < 46)
        check(2 * boxes.expansion(23) > m * (m - 1) // 6)
    check(circle68.shared(21, 1)[0] == 33)


def half_bounds(m, charges, primary, double):
    # Values in halves. An extra unit per retained mark for a >= 23.
    k = 68 - m
    costs = {21: 3, 22: 15}
    for a in range(23, k + 10):
        cost = charges(68, a, audit.path.pure(a))[1]
        check(cost % 8 == 0)
        costs[a] = cost // 8 + 12
    check(9 * k <= 12 * m)
    floor = 23 if m >= 52 else 22
    best = low = 0

    def visit(q, size, last, small, bill, top, old):
        nonlocal best, low
        best = max(best, bill)
        if primary + 15 + F(bill, 2) >= double:
            if m == 47:
                check(primary + 9 + F(old, 16) < F(7565, 12) + 4 * F(261, 16))
            else:
                check(m == 48 and q == 1 and top == 29)
                check(exclusive68.bound(68, 48, 29) + 30 < double)
        if top < floor:
            low = max(low, bill)
        for a in range(21, last + 1):
            count = q + 1
            b = small + int(a == 21)
            load = size + a - 9 * count
            used = sum(i // m for i in range(9 * count)) + sum(
                i // k for i in range(load)
            )
            if used + comb(b, 2) > 9 * comb(count, 2):
                continue
            check(count < 60)
            visit(
                count,
                size + a,
                a,
                b,
                bill + costs[a],
                top or a,
                old + charges(68, a, audit.path.pure(a))[1],
            )

    visit(0, 0, k + 9, 0, 0, 0, 0)
    return F(best, 2), F(low, 2)


def face_price(table, den):
    charges = {
        (0, 2): table["+opp"][0],
        (0, 1): table["+arctic"][0],
        (1, 0): table["+xext"][0],
    }
    e = table["E"][0]
    for d, want in ((5, 2814), (6, 3924)):
        worst = max(
            sum(
                charges.get((p, word[i - 1] + word[(i + 1) % d]), 0)
                for i, p in enumerate(word)
            )
            for word in product(range(2), repeat=d)
        )
        check(worst == want)
    return F(3 * e - 2814, den[0]), F(6 * e - 3924, den[0])


def verify(demand, charges):
    audit_segment.transitions()
    x, e = reserve()
    required = 68 * 67 - 64 * (2 + x + 4 * e) + 12 * e
    check(required == F(7565, 12) == demand(68)[1] / 16)
    den, table = side.read(half66.TABLE, half66.COLUMNS)
    demand_half = 68 * 67 - 128 - F(64 * table["X"][0] + 244 * table["E"][0], den[0])
    check(demand_half == F(11199, 17))
    small_prices()
    pent, hexagon = face_price(table, den)
    check(pent == F(10254, 272) and hexagon == F(22212, 272))
    for m, (one, two, piece, primary, secondary, faces) in BOUNDS.items():
        if m >= 49:
            large_oval(m)
            print("PASS tracks 68", m, segments(m), splits(m), flush=True)
        check(not any(audit.path.full(68, m)))
        caps = audit.labels.capacities(m, audit.path.circle(68))
        budget = audit.path.budget(68, m, 0) // 6
        profile = Prices(68, m, caps, budget, piece, primary)
        dense.verify(
            68,
            m,
            one,
            two,
            piece,
            min(m, 48),
            middle60.chords,
            profile=profile,
            max_split=48,
        )
        print(
            "class comparisons",
            profile.count,
            "two only",
            profile.two,
            "AAB",
            profile.rejected,
        )
        check(audit.path.class_costs(caps, budget, one, two, piece) == 16 * primary)
        check(middle60.secondaries(68, m, charges) == 8 * secondary)
        other, low = half_bounds(m, charges, primary, demand_half + 2 * pent)
        check(primary + 15 + low < demand_half)
        full = primary + 15 + other
        check(full < demand_half + hexagon)
        pentagons = (full - demand_half) // pent
        check(pentagons == (2 if m <= 48 else 1 if m <= 50 else 0))
        print("PASS half price", m, other, low, full, "pentagons", min(1, pentagons))
        total = primary + 9 + F(secondary, 2)
        check(total < required + min(124, 3 * (2 + x + 4 * e)))
        check((total - required) // (2 * e) == faces)
        print("PASS 68", m, "max", total, "excess faces", faces, flush=True)
    check(comb(68, 2) - 3 * 738 == 64 and 738 == 68 * 65 // 6 + 2)


if __name__ == "__main__":
    import frontier60

    verify(frontier60.demand, frontier60.charges)
