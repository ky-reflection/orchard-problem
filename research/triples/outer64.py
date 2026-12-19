"""Prices at 64 with 47 or 48 smooth originals. See outer64.md."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, isqrt

import arc65
import audit72 as audit
import balance65
import compact60
import fan_labels_dense_audit as dense
import middle60
import near64
import polyfan_flex_boxes as boxes
import population67 as pop
import ranks64
import side_boxes
import sums65
import twopath65
from audit_120 import check
from pair_profile import Profile, sites

# Ordinary piece cap, exceptions, pair tests, secondary price.
ROWS = {47: (474, 5, 607, F(87, 2)), 48: (480, 33, 2918, 39)}


def grid(v):
    return 6 * v - 12 * (isqrt(12 * v - 4) + 1) + 66


def corners(cells, low):
    """All intersections with three intervals containing at least low sites."""
    todo = [frozenset(cells)]
    seen = set()
    while todo:
        box = todo.pop()
        if box in seen or len(box) < low:
            continue
        seen.add(box)
        width = 0
        for i, col in enumerate(zip(*box)):
            a, b = min(col), max(col)
            width += b - a + 1
            for edge in (a, b):
                if len(box) - col.count(edge) >= low:
                    todo.append(frozenset(p for p in box if p[i] != edge))
        yield box, width


def secondary(m, price, pair):
    """A secondary of size m, apart from a full circle of that size."""
    check(m in (25, 26))
    if m == 26:
        # The complete mixed pair, with its separate circle charge.
        b = side_boxes.d.B
        check(b.pair(13)[0] + b.circle(13)[0] <= 0)
    dense.verify(64, m, 200, pair, 540, m, middle60.chords)
    check(max(grid(v) for v in range(21, 30)) + 15 <= price)
    peak = 0
    tests = 0
    for kind, z, cells in boxes.domains(m):
        if kind == "pair" or kind == "circle" and z[0] == m:
            continue
        peak = max(peak, len(cells))
        for box, j in corners(cells, 30):
            compact60.check_box(box, j, 48, 5, 4 * price)
            tests += 1
    # A positive signed piece has >=21 sites. If two are in different
    # classes the pair size applies, otherwise the domain size applies.
    cap = max(peak, pair)
    check(cap < 63 and boxes.expansion(42) + boxes.expansion(21) > audit.path.pure(m) // 6)
    check(3 * boxes.expansion(21) > audit.path.pure(m) // 6)
    for v in range(21, cap - 20):
        for w in range(21, cap - v + 1):
            check(grid(v) + grid(w) + 15 <= price)
    print("PASS proper secondary", m, price, peak, pair, tests)


def full26():
    check(side_boxes.bound(26)[0] == 36 * 16)
    pivots = [
        (z, e)
        for z in range(26) for e in range(26)
        if (z + 2 * e) % 26 == 0 and (3 * z + 3) % 26 <= 6
        and (z - e) % 26 not in (0, 1, 25)
    ]
    check(pivots == [(0, 13), (8, 22), (18, 4)])
    check(36 + F(5, 2) * len(pivots) == ROWS[47][-1])


def exterior(m, degree):
    """Upper bound on triples and ordinary pairs entirely off the selection."""
    k = 64 - m
    check(len(degree) == m and sum(degree) % 6 == 0)
    D = comb(m, 2) - sum(degree) // 2
    cross = k * (m - k + 1)
    b, r = divmod(D + cross - 60, 3)
    check(r == 0)
    mandatory = sum(max(1, 2 * m - 65 - v) for v in degree)
    return (120 - mandatory - cross + 2 * b) // 2


def circle_cost(size, selected):
    """Three times a lower bound for triples inside selected circle ranks."""
    return comb(selected, 2) - (size - selected) * (selected // 2) - selected


def shifted(x, y, t, g, need):
    m = x + y
    k, a = 64 - m, min(0, g)
    used = set(range(-a, x - a)) | set(range(g - a, g + y - a))
    S, total = max(used), t + g - 3 * a
    check(len(used) == m and S >= 36 and S + 1 - m < min(x, y) - 1)
    if 2 * total > 3 * S:
        total, used = 3 * S - total, {S - i for i in used}
    check(S < total and 8 * ((need + k - 1) // k) - 45 > 3 * S - total)
    counts = Counter(total - i - j for i, j in combinations(used, 2))
    holes = sum(min(k, counts[z]) for z in range(S + 1) if z not in used)
    tangents = sum(total - 2 * i in used and total != 3 * i for i in used)
    cost = sums65.shared(total - S, 2 * S - total, k) + tangents + holes
    check(cost < need, x, y, t, g, need, cost)
    return need - cost


def peaks():
    cells = sites(28, 20, 1, 36)
    low = next(i for i in range(21, len(cells) + 1) if grid(i) >= 498)
    seen = []
    for box, j in corners(cells, low):
        if 6 * len(box) - 12 * j + 66 < 498:
            continue
        check(6 * len(box) - 12 * j + 66 == 498 and len(cells) - len(box) < 8)
        degree = {
            p: sum((p[0] + i, p[1] + h, p[2] + k) in box for i, h, k in boxes.MOVES)
            for p in box
        }
        check(sum(degree.values()) == 6 * len(box) - 2 * j)
        check(all(4 <= p[2] <= 16 for p, d in degree.items() if d == 5))
        seen.append((len(box), j))
    check(sorted(seen) == [(168, 48), (170, 49)])
    # A BBB mark has z+2e=j. Test every pivot that could use a
    # noncentral flex.
    for j in range(27, 32):
        for z in range(2, 18):
            if abs(3 * z - j) > 27 - 3:
                check(z == 2 and j == 31 and all(z + 2 * e != j for e in range(3, 17)))


def two_odd(x, y, t, keys):
    m = x + y
    check(len(keys) == 2 and (1, t) in keys)
    j = next(i for p, i in keys if p == 3)
    if 2 * t > 2 * x + y - 3:
        t, j = 2 * x + y - 3 - t, 3 * (y - 1) - j
    check((x, y, t) in ((29, 18, 36), (28, 20, 36)))
    check(3 * (y - 3) < 2 * (x - 1))
    check(3 <= t - y <= t + x <= 3 * x - 6)
    check(dense.priced(sites(y, 0, 0, j), 0))
    cut = 480 if m == 47 else 492
    model = sites(x, y, 1, t)
    check(dense.priced(model, 480 if m == 47 else 498))
    budget = audit.K(64, m) // 6
    caps = audit.labels.capacities(m, 33)
    check(Profile(64, m, caps, budget, cut, cut).best(len(model), budget, True) <= cut)
    if m == 48:
        check(27 <= j <= 31)
        rows = dense.completions(x, y)[1]
        degree = [a + b for a, b in zip(rows[1, t], rows[3, j], strict=True)]
        check(exterior(m, degree) <= 7)
        check(circle_cost(25, 16) > 3 * 7)


@cache
def expensive(m, limit):
    return tuple(
        (x, m - x, t) for x in range(8, m - 3) for t in dense.windows(x, m - x)
        if not dense.priced(sites(x, m - x, 1, t), limit)
    )


class Prices(near64.Prices):
    def path_prices(self, length, omit_sums):
        check(length == 45)
        dense.path_prices(self.m - 1, self.limit, 44)
        dense.path_prices(self.m - 1, self.limit, 45, omit_sums)
        gaps = []
        odd = 0
        for x, y, t in expensive(self.m, self.limit):
            for kind, _, g, keys, need in twopath65.survivors(64, self.m, x, y, t):
                if kind == "shift":
                    gaps.append(shifted(x, y, t, g, need))
                else:
                    check(kind == "BBB", x, y, t, keys)
                    two_odd(x, y, t, keys)
                    odd += 1
            self.rejected += 1
        print("PASS shifted and odd", self.m, len(gaps), min(gaps), odd)

    def paths(self, x, y, a, i, b, j, v, w):
        if (self.m, x, y, a, b) == (48, 33, 15, 0, 1) and (i, j) in (
            (26, 41), (27, 42), (69, 36), (70, 37)
        ):
            self.count += 1
            twopath65.exclude(64, 48, x, y, j, (a, i))
        else:
            super().paths(x, y, a, i, b, j, v, w)


def primary(m, limit, rejected, tests):
    cap = audit.labels.capacities(m, audit.path.circle(64))
    budget = audit.K(64, m) // 6
    check(not any(audit.path.full(64, m)))
    profile = Prices(64, m, cap, budget, limit, limit)
    skipped = tuple(
        ((x, y, t), 6 * len(sites(x, y, 1, t)) + 66) for x, y, t in expensive(m, limit)
    )
    dense.verify(
        64, m, 176, 175, limit, 45, middle60.chords, profile=profile,
        max_split=44, grid=True, omit_sums=tuple(range(62, 71)), aab_limits=skipped,
    )
    check((profile.rejected, profile.count) == (rejected, tests))
    check(audit.path.class_costs(cap, budget, 176, 175, limit) == 16 * limit)
    print("PASS classes at 64", m, budget, limit, profile.count, profile.rejected)


def verify(charges):
    lower = pop.demand(64, *balance65.prices()[48, 5])
    secondary(25, 29, 45)
    secondary(26, 40, 53)
    full26()
    peaks()
    for m, (limit, rejected, tests, rest) in ROWS.items():
        ranks64.verify(m)
        print("PASS split", m, arc65.splits(64, m, 45))
        primary(m, limit, rejected, tests)
        check(pop.secondary(64, m, 48, 5, charges, 72 - m) <= rest)
        check(64 - m + 27 - (73 - m) == 18 < 21)
        ordinary = limit + 15 + rest
        if m == 47:
            special = 480 + 10 + rest
        else:
            check(pop.secondary(64, m, 48, 5, charges) == rest)
            check(pop.secondary(64, m, 48, 5, charges, 24) <= 29)
            special = max(492 + 10, 498 + 5) + 29
        total = max(ordinary, special)
        check(total <= 535 < lower)
        print("PASS outer", 64, m, ordinary, special, "gap", lower - total)


if __name__ == "__main__":
    from frontier60 import charges

    verify(charges)
