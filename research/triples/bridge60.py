"""Smooth populations 42 through 48. See lists60.md."""

from collections import Counter
from functools import cache
from itertools import combinations

import abc60
import audit72 as audit
import deletion64
import exclusive68
import fan_labels_dense_audit as dense
import four60
import lists60
import middle60
import outer64
import selection63 as sel
import small60
import splits60
import sums65
import triplet60
import twopath65 as two
from audit_120 import check
from pair_profile import Profile, sites

# Single class, pair cutoff, ordinary piece limit, whole excluding exceptional pieces.
ROWS = {42: (146, 152, 360, 360), 43: (153, 153, 360, 366),
        44: (153, 153, 372, 372), 45: (153, 153, 384, 384),
        46: (153, 153, 390, 390), 47: (153, 156, 402, 402),
        48: (153, 159, 408, 408)}

OMIT = frozenset((x, t) for x in (42, 43) for t in range(56, 3 * (x - 1) - 55))
EXTRA = frozenset([(41, t) for t in range(56, 65)] + [(42, 55), (42, 68)])


def selection(m):
    check(set(lists60.OMIT) == {t for x, t in OMIT if x == 42})
    check(all(t in lists60.OMIT or t - 3 in lists60.OMIT for x, t in OMIT if x == 43))
    if m >= 44:
        print("PASS selection of 44", m, sel.segments(60, m, 44), sel.split(60, m, 44, grid=True))


def deletion():
    # If the secondary is a full 27-circle, these labels are impossible.
    limits = {}
    for x, t in EXTRA:
        check(deletion64.surviving(x, deletion64.ranks(x, t)) >= 52)
    for u in (41, 42):
        for N in range((u + 1) // 2, 29):
            x = u - N
            for t in range(2):
                check(deletion64.surviving(u, deletion64.split(N, x, t)) >= 52)
            limits[N, x] = 360
    check(2 * (572 - 52 - 27 * 24 // 6) + 54 < 27 * 33)
    return limits


def shifted(m, x, y, t, g, need):
    """Reapply the one-path comparison after filling at most two holes."""
    u, k = x + y, 60 - m
    low = min(0, g)
    used = set(range(-low, x - low)) | set(range(g - low, g + y - low))
    S, total = max(used), t + g - 3 * low
    check(len(used) == u == 45 and S + 1 - u < min(x, y) - 1)
    if 2 * total > 3 * S:
        used = {S - i for i in used}
        total = 3 * S - total
    spare = m - u
    marks = (need - spare * (u // 2) + k - 1) // k
    first = max(dense.lower_order(60, m, u), 8 * marks - 45)
    check(S < total and 3 * S - total < first)
    tangents = sum(total - 2 * i in used and total != 3 * i for i in used)
    pairs = Counter(total - i - j for i, j in combinations(used, 2))
    holes = sum(min(k, pairs[i]) for i in range(S + 1) if i not in used)
    extra = 0
    for q in range(first, max(first, 2 * S + 1) + 1):
        counts = Counter((total - i - j) % q for i, j in combinations(used, 2))
        fees = [max(0, v - k * (i <= S)) for i, v in counts.items() if i not in used]
        extra = max(extra, sum(sorted(fees, reverse=True)[:spare]))
    paid = sums65.shared(total - S, 2 * S - total, k) + tangents + holes + extra
    check(paid < need, m, x, y, t, g, need, paid)


@cache
def mark_cap(x, y, t, limit, price):
    """The exceptional AAB piece is the only positive signed piece."""
    cells = sites(x, y, 1, t)
    first = next(v for v in range(21, len(cells) + 1) if outer64.grid(v) > limit)
    check(len(cells) - first < 21 and 3 * (y - 3) < 2 * (x - 1))
    check(dense.priced(cells, price))
    if price != 384:
        return 4
    tested = 0
    for box, J in outer64.corners(cells, first):
        if four60.raw(len(box), J) < 384:
            continue
        check(four60.raw(len(box), J) == 384)
        pivots = [c for a, b, c in box if b - a == 4 and sum(
            (a + i, b + j, c + h) in box for i, j, h in outer64.boxes.MOVES
        ) == 5]
        check(pivots and 3 * (max(pivots) - min(pivots)) < x - 1)
        tested += 1
    check(tested)
    return 3


def exception(m, x, y, t, limit, keys):
    check(m in (44, 45, 46) and x + y == min(m, 45))
    for p, j in keys:
        if (p, j) != (1, t):
            check(len(sites(x, y, p, j)) < 21)
    price = exclusive68.price(sites(x, y, 1, t), limit)
    check(limit < price <= limit + 12)
    marks = mark_cap(x, y, t, limit, price)
    secondary = small60.OTHER[m]
    if m == 45 and price == 396:
        forced = [row for key in keys for row in two.triples(x, y)[key]]
        check(deletion64.surviving(m, forced) >= 90)
        # A full 24-circle would have at least 84 internal triples.
        check(2 * (572 - 90 - 84) + 54 < 24 * 36)
        secondary = small60.packing(m, True)
    return max(price + 4 * marks, price - 6 + 16) + secondary


@cache
def expensive(u, limit, one):
    return tuple(
        (x, u - x, t, v) for x in range(8, u - 3)
        for t, v in dense.windows(x, u - x).items()
        if 2 * t <= x + u - 3 and
        (v > one or not dense.priced(sites(x, u - x, 1, t), limit))
    )


class Prices(Profile):
    def path_prices(self, length, omit_sums):
        m = self.m
        pad = min(43, m)
        dense.path_prices(pad, self.limit, self.short)
        for x in range(self.short + 1, length + 1):
            for t in dense.layers(x)[0]:
                if (x, t) not in self.omit:
                    check(dense.priced(sites(x, 0, 0, t), self.limit), m, x, t)
        check(max(dense.top(dense.windows(x, pad - x)) for x in range(8, pad - 3))
              <= self.single)
        self.high = 0
        for u in range(44, m + 1):
            for x, y, t, v in expensive(u, self.limit, self.single):
                self.rejected += 1
                for kind, _, g, keys, need in two.survivors(60, m, x, y, t):
                    if kind == "shift" and m >= 45:
                        shifted(m, x, y, t, g, need)
                        continue
                    check(v <= self.single)
                    self.high = max(self.high, exception(m, x, y, t, self.limit, keys))


def primary(m, one, pair, limit, whole, full27=False):
    check(not any(audit.path.full(60, m)))
    caps = audit.labels.capacities(m, audit.path.circle(60))
    budget = audit.K(60, m) // 6
    profile = Prices(60, m, caps, budget, limit, whole)
    profile.single = one
    profile.short = 40 if full27 else 41
    profile.omit = OMIT | EXTRA if full27 else OMIT
    dense.verify(
        60, m, one, pair, limit, min(m, 43), middle60.chords,
        profile=profile, omitted=splits60.OMIT, rank_omissions=profile.omit,
        max_split=43, grid=True, aab_cap=one, split_prices=deletion() if full27 else None,
        abc_limit=138 if m >= 47 else None,
    )
    if m == 48:
        check((one, pair) == (153, 159))
        triplet60.verify(profile)
    else:
        check(audit.path.class_costs(caps, budget, one, pair, limit) <= 16 * whole)
    print("PASS primary", m, budget, whole, "profiles", profile.count,
          "AAB tests", profile.rejected, "exceptional total", profile.high)
    return max(profile.high, whole + 24 + (78 if full27 else small60.OTHER[m]))


def verify():
    demand = four60.demand()
    lists60.verify()
    splits60.verify()
    small60.verify()
    abc60.verify()
    for m, row in ROWS.items():
        selection(m)
        paid = primary(m, *row)
        if m == 42:
            paid = max(paid, primary(42, 146, 145, 336, 336, full27=True))
        check(paid < demand)
        print("PASS bridge", m, paid, "gap", demand - paid, flush=True)


if __name__ == "__main__":
    verify()
