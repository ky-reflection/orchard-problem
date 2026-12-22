"""Conditional exclusions at 64 with 45 or 46 on a cubic. See deletion64.md."""

from fractions import Fraction as F
from itertools import combinations

import arc65
import audit72 as audit
import balance65
import chains64
import deletion64
import exclusive68 as ex
import fan_labels_dense_audit as dense
import middle60
import outer64
import polyfan_flex_boxes as boxes
import population67 as pop
import ranks64
import selection63 as sel
import side_boxes
import tracks68
from audit_120 import check
from pair_profile import Profile

ROWS = (45, 46)
OMITTED = tuple((size, 45 - size) for size in range(23, 31))


def splits(m):
    best = 1000
    for size, x in OMITTED:
        check(not tracks68.closed(m, 45, size, 64))
        for shift in (0, 1):
            tau = sum((2 * i + shift) % size < x for i in range(size))
            inside = (x * size - tau) // 2
            gap = sel.need(64, 45, inside) - arc65.outside(64, m, size, x, tau)
            check(gap > 0, m, size, tau, gap)
            best = min(best, gap)
    return best


def rank_marks(t, pivots):
    """At most three marks on one of the large 28-site rank pieces."""
    check(39 <= t <= 42)
    for z in pivots:
        check(z % 2 == t % 2 and abs(3 * z - t) > 3)
    for a, b, c, d in combinations(sorted(pivots), 4):
        if b == a + 2 and d == c + 2:
            check(t - 3 * (a + 1) <= 27 or t - 3 * (a + 1) != 3 * (c + 1) - t)


def check_peak(kind, key, cells, j):
    check(6 * len(cells) - 12 * j + 66 == 54)
    degrees = {
        p: sum((p[0] + i, p[1] + a, p[2] + b) in cells for i, a, b in boxes.MOVES)
        for p in cells
    }
    check(sum(degrees.values()) <= 6 * len(cells) - 2 * j)
    if sum(degrees.values()) < 6 * len(cells) - 2 * j:
        return
    sites = [p for p in cells if degrees[p] == 5]
    if kind == "rank":
        possible = {key - a - b for p in sites for a, b in combinations(p, 2) if b - a == 4}
        rank_marks(key, possible)
        return
    check(kind == "split" and key[:2] in ((10, 18), (11, 17)))
    N = key[1]
    pivots = {p[0] for p in sites}
    if 3 * (max(pivots) - min(pivots) + 2) >= N:
        check(N == 17 and min(pivots) >= 3 and max(pivots) <= 7)
        # Two flexes can then lie only near the two extreme pivots.
        check(3 * (7 - 2) < N)


def secondary28():
    """No closed circle of length >=27. Work at price 63."""
    dense.verify(64, 28, 200, 60, 540, 28, middle60.chords)
    dense.path_prices(28, 48, 27)
    check(max(dense.top(dense.windows(x, y, 28 - x - y))
              for x in range(4, 21) for y in range(4, 25 - x)) <= 43)
    check(3 * boxes.expansion(21) > audit.path.pure(28) // 6)
    check(side_boxes.d.B.pair(14)[0] + side_boxes.d.B.circle(14)[0] <= 48 * 16)
    check(max(outer64.grid(v) for v in range(21, 44)) <= 48)
    for v in range(21, 40):
        for w in range(21, 61 - v):
            check(outer64.grid(v) + outer64.grid(w) <= 48)
    peak = 0
    for m in range(12, 29):
        for kind, z, cells in boxes.domains(m):
            if kind == "pair" or kind == "circle" and z[0] >= 27:
                continue
            check(len(cells) <= 60)
            for box, j in outer64.corners(cells, 44):
                if 6 * len(box) - 12 * j + 66 > 48:
                    check(m == 28)
                    check_peak(kind, z, box, j)
                    peak += 1
    print("PASS proper 28 without a long circle", peak)


def full28():
    check(side_boxes.bound(27)[0] <= 54 * 16 and side_boxes.bound(28)[0] <= 66 * 16)
    pivots = [
        (z, e) for z in range(28) for e in range(28)
        if (z + 2 * e) % 28 == 0 and (3 * z + 3) % 28 <= 6
        and (z - e) % 28 not in (0, 1, 27)
    ]
    check(pivots == [(0, 14), (10, 23), (18, 5)])


def prices(m, limit, amount, one, first):
    class Measured(Profile):
        def path_prices(self, length, omit_sums):
            check(length == 45)
            # Lower piece limits are checked separately on all domains.
            dense.path_prices(m, 468, length, omit_sums)

    caps = audit.labels.capacities(m, 33)
    room = audit.K(64, m) // 6
    check(not any(audit.path.full(64, m)))
    profile = Measured(64, m, caps, room, limit, amount)
    dense.verify(
        64, m, one, one, 468, 45, middle60.chords,
        grid=True, profile=profile, max_split=45, omitted=OMITTED,
        omit_sums=tuple(range(first, 133 - first)),
    )
    check(audit.path.class_costs(caps, room, one, one, limit) == 16 * amount)
    print("PASS primary with cuts", m, limit, amount, one, profile.count)


def primary(m):
    base = 438 if m == 45 else 450
    exceptions = {(size, 44 - size): 462 for size in range(23, 29)}
    dense.verify(
        64, m, 300, 220, base, 43, middle60.chords,
        grid=True, max_split=45, omitted=OMITTED, split_prices=exceptions,
    )
    for s in (44, 45):
        for kind, z, cost, _, _ in ex.models(s, base):
            if kind == "rank":
                t = min(z, 3 * (s - 1) - z)
                if s == 45 and t >= m + 15:
                    continue
                check((s == 44 and 60 <= t <= 64) or (s == 45 and t in (59, 60)))
                if m == 45 and cost > 456:
                    check(s == 44 and t in (63, 64))
            else:
                if z in OMITTED:
                    continue
                check(z in exceptions)
                if m == 45 and cost > 456:
                    check(z[0] in (25, 26))
            check(cost <= (462 if m == 45 else 468))

    if m == 45:
        prices(45, 438, 444, 172, 60)
        prices(45, 456, 456, 172, 60)
        prices(45, 462, 462, 172, 60)
        for t in (63, 64):
            for z in range(2, 42):
                if abs(3 * z - t) <= 3:
                    for e in range(3, 41):
                        if abs(z - e) >= 3:
                            check(0 < abs(z + 2 * e - t) < 44)
        check(all(3 * (44 - N - 3) < 2 * N for N in (25, 26)))
    else:
        prices(46, 450, 450, 172, 60)
        prices(46, 468, 468, 176, 61)


def verify(charges):
    lower = pop.demand(64, *balance65.prices()[48, 5])
    chains64.verify()
    deletion64.verify()
    print("PASS at length 46", ranks64.long_path(46), arc65.splits(64, 46, 46))
    outer64.secondary(27, 52, 55)
    secondary28()
    full28()
    for m in ROWS:
        print("PASS splits at 45 through oval size 30", m, splits(m))
        primary(m)
        check(pop.secondary(64, m, 48, 5, charges, 26) <= (63 if m == 45 else 51))
        check(64 - m + 27 - 27 <= 19)
    first = max(444 + 15 + F(147, 2), 456 + 15 + 63, 462 + 10 + 63)
    second = max(450 + 15 + 69, 468 + 15 + 52)
    check(first == second == 535 < lower)
    print("PASS 45 and 46 at 64", first, second, "gap", lower - first)


if __name__ == "__main__":
    from frontier60 import charges

    verify(charges)
