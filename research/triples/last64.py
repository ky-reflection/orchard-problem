"""The final smooth population at 64. See last64.md."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import comb

import arc65
import audit72 as audit
import balance65
import chains64
import deletion64 as deletion
import exclusive68 as ex
import fan_labels_dense_audit as dense
import middle60
import middle64
import outer64
import polyfan_flex_boxes as boxes
import population67 as pop
import selection63 as sel
import small64
import tracks68
from audit_120 import check
from pair_profile import sites

ROWS = (44,)
RANK = {59: 432, 60: 444, 61: 450, 62: 456, 63: 462, 64: 462}
SPLIT = {24: 456, 25: 462, 26: 462, 27: 456, 28: 444}


def primary():
    caps = audit.labels.capacities(44, 33)
    check(audit.path.circle(64) == 33 and audit.K(64, 44) // 6 == 242)
    check(not any(audit.path.full(64, 44)))
    ignored = tuple((N, 44 - N) for N in (22, 23))
    for N in range(22, 29):
        check(not tracks68.closed(44, 44, N, 64))
        if N >= 24:
            continue
        for t in (0, 1):
            tau = sum((t - 2 * i) % N < 44 - N for i in range(N))
            p = (N * (44 - N) - tau) // 2
            check(sel.need(64, 44, p) > arc65.outside(64, 44, N, 44 - N, tau))
    dense.verify(64, 44, 171, 171, 462, 44, middle60.chords, grid=True, omitted=ignored)
    for cut in (432, 444, 456, 462):
        check(audit.path.class_costs(caps, 242, 171, 171, cut) == 16 * cut)

    # The small price is used when another support carries a long closed circle.
    skipped = ignored + tuple((N, 44 - N) for N in SPLIT)
    dense.verify(
        64, 44, 169, 169, 426, 44, middle60.chords, grid=True, omitted=skipped,
        omit_sums=tuple(range(59, 71)), split_prices={},
    )
    check(audit.path.class_costs(caps, 242, 169, 169, 426) == 16 * 426)
    for kind, z, price, _, _ in ex.models(44, 426):
        if kind == "rank":
            check(price == RANK[min(z, 129 - z)])
        elif z not in ignored:
            check(price == SPLIT[z[0]])
    # The remaining selections were checked by deletion64.verify().
    check(deletion.surviving(44, deletion.ranks(44, 59)) == 78)
    check(2 * (652 - 78 - (29 * 26 + 5) // 6) + 60 < 29 * 35)
    check(all(3 * (44 - N - 3) < 2 * N for N in range(25, 29)))
    print("PASS unmarked caps at 44 and the closed-circle cut")


def ranks(t):
    """B bounds chords, w bounds triples entirely outside the primary."""
    p = len(deletion.ranks(44, t))
    upper = 0
    total = Counter(sum(row) for row in combinations(range(44), 3))
    for q in range(44, max(67, 130 - t)):
        inside = sum(total[j] for j in range(t % q, 130, q))
        if inside > 242:
            continue
        cap = 20 * chains64.finite(q, 44, t)
        if q < 67:
            check(sel.need(64, 44, inside) - cap >= 6)
        else:
            check(inside == p)
            upper = max(upper, cap)

    # A mark on one literal sum has a same-parity pivot and a unique tangent.
    # The central flex cannot occur. An integer noncentral flex would force
    # an integer real period of at most 66.
    check(all(abs(3 * f - t) <= 66 for f in range(1, 43)))
    for z in range(2, 42):
        for e in range(3, 41):
            if z + 2 * e == t and abs(z - e) >= 3:
                check(z % 2 == t % 2 and abs(3 * z - t) > 3)
    c, d = t - 43, 86 - t
    common = chains64.common(44, t, ())
    tangent = sum(0 <= t - 2 * i < 44 and t != 3 * i for i in range(44))
    for g in range(d + 1):
        sizes = middle60.layers(c, g) + middle60.layers(d, g)
        for a in range(21):
            separate = min(13 * a, sum(min(h, a) for h in sizes))
            other = (20 - a) * max(min(2 * g, common), (2 * d + 1) // 5)
            upper = max(upper, separate + other + tangent)
    w = (484 - 2 * p - (comb(44, 2) - 3 * p - upper)) // 2
    check(common == 11 and w <= 5, t, p, upper, w)
    if t >= 61:
        degrees = Counter(i for row in deletion.ranks(44, t) for i in row)
        check(sum(sorted(degrees.values())[:-9]) >= 510)
    return p, upper, w


def oval(N, t):
    """Lower bound for occupied pairs on the 35 exclusive points."""
    x = 44 - N
    p = len(deletion.split(N, x, t))
    high = [i for i in range(N) if (t - 2 * i) % N >= x]
    low = [i for i in range(N) if i not in high]
    goal = 404 if N <= 26 else 390
    tests = 0
    for r in (3, 7, 9):
        k = 9 - r
        for b in range(k + 1):
            base = 3 * p - 2 * (k * x - b) - r * (N - k)
            if base >= goal:
                continue
            for left in combinations(high, k - b):
                for right in combinations(low, b):
                    extra = sum((t - i - j) % N < x for i, j in combinations(left + right, 2))
                    check(base + extra >= goal, N, t, left, right)
                    tests += 1
    return tests


def aab():
    dense.path_prices(28, 48, 0)
    count = 0
    for x, y, t in outer64.expensive(29, 48):
        points = sites(x, y, 1, t)
        check(dense.priced(points, 60))
        rows = [(i, j, x + t - i - j) for i, j in combinations(range(x), 2) if 0 <= t - i - j < y]
        degree = Counter(z for row in rows for z in row)
        check(sum(sorted(degree[i] for i in range(29))[:-9]) >= 149)
        # Every pivot lies in the short path. At amount 54 four marks suffice.
        check(len({z for z in range(2, y - 2) if (t - z) % 2 == 0}) <= 4)
        for box, j in outer64.corners(points, 47):
            raw = 6 * len(box) - 12 * j + 66
            if raw <= 54:
                continue
            check(raw == 60)
            # At the full price the two ranks e-2,e+2 differ by exactly four.
            # These missing-neighbour tests are on the induced graph.
            deg = {
                p: sum((p[0] + a, p[1] + b, p[2] + c) in box for a, b, c in boxes.MOVES)
                for p in box
            }
            check(sum(deg.values()) <= 6 * len(box) - 2 * j)
            if sum(deg.values()) == 6 * len(box) - 2 * j:
                check(sum(b - a == 4 and d == 5 for (a, b, _), d in deg.items()) <= 2)
                count += 1
    check(max(outer64.grid(i) for i in range(21, 47)) <= 54)
    return count


def secondary():
    """The 29-point case without any closed circle of size 27 through 29."""
    dense.verify(64, 29, 200, 66, 500, 29, middle60.chords)
    check(audit.path.pure(29) // 6 == 126)
    for m in range(12, 30):
        for kind, z, cells in boxes.domains(m):
            if kind == "pair" or kind == "circle" and z[0] >= 27:
                continue
            check(len(cells) <= 61)
            if kind in ("repeat", "separate", "circle"):
                check(dense.priced(tuple(cells), 48))
    check(max(
        dense.top(dense.windows(x, y, 29 - x - y))
        for x in range(4, 22) for y in range(4, 26 - x)
    ) <= 44)
    check(outer64.grid(44) == 54)

    # Two or more positive signed pieces. Two in the same class or three
    # in at most two classes fit within 66. Three classes use the budget.
    check(4 * boxes.expansion(21) > 126 and 4 * 21 > 66)
    for length in (2, 3):
        for row in combinations_with_replacement(range(21, 46), length):
            if sum(row) > 66 and (length != 3 or sum(map(boxes.expansion, row)) > 126):
                continue
            amount = sum(map(outer64.grid, row))
            if amount > 48:
                check(row == (21, 44) and amount == 54)
                check(sum(row) > 61 and sum(map(boxes.expansion, row)) == 110)
    check(3 * boxes.expansion(21) + (4 * 21 - 3 * 21) > 126)
    check(3 * 110 - 9 * 14 == 204)

    # Shorter paths and splits are covered by middle64.secondary28().
    scores = {}
    for kind, z, price, _, e in ex.models(29, 48):
        check(price <= 72 and e >= 170)
        if kind == "rank":
            if z > 42:
                continue
            rows = (deletion.ranks(29, z),)
        else:
            N, x = z
            if N == 20:
                check(price == 60 and 3 * (x - 3) < N)
                continue
            rows = tuple(deletion.split(N, x, t) for t in (0, 1))
        scores[z] = min(deletion.surviving(29, r) for r in rows)
    check(min(scores.values()) == 9)
    print("PASS secondary deletion minima", scores, "AAB peak boxes", aab())


def verify():
    small64.verify()
    primary()
    print("PASS primary ranks (internal, chords, outside)", [ranks(t) for t in range(60, 65)])
    print("PASS oval residual pairs", sum(oval(N, t) for N in SPLIT for t in (0, 1)))
    secondary()
    small64.circle(29, 84, 4)
    check(64 - 44 - 27 + 27 < 21)
    # E_X + e <= 552. For the two-class case use also 2(d+e) <= 1425.
    check(404 + 149 > 552 and 390 + 170 > 552 and 2 * (510 + 204) > 1425)
    lower = pop.demand(64, *balance65.prices()[48, 5])
    bills = (
        426 + 15 + 94, 432 + 15 + 87, 462 + 10 + 63,
        444 + 15 + 69, 462 + 5 + 65, 456 + 10 + 69,
    )
    check(max(bills) == 535 and lower - 535 == F(21, 356))
    print("PASS last population at 64", bills, "gap", lower - max(bills))


if __name__ == "__main__":
    deletion.verify()
    middle64.secondary28()
    verify()
