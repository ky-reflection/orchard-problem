"""Exterior and spare charges for two large populations at 64. See near64.md."""

from bisect import bisect_right
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations

import arc65
import audit72 as audit
import balance65
import fan_labels_dense_audit as dense
import middle60
import population67 as pop
import selection63 as sel
import sums65
import twopath65
from audit_120 import check
from pair_profile import Profile, sites

ROWS = {49: (486, 84), 50: (504, 129)}


@cache
def debts(n, u, t, q, extras=()):
    labels = set(range(u)) | set(extras)
    check(len(labels) == u + len(extras))
    pairs = Counter((i + j) % q for i, j in combinations(labels, 2))
    size = len(labels)
    amount = n - size
    for i in labels:
        j = (t - 2 * i) % q
        degree = 2 * (pairs[(t - i) % q] - (j != i and j in labels))
        amount += max(1, 2 * size - n - 1 - degree)
    return amount


def extended(m):
    """Exclude every size-46 segment, with parity for small literal sums."""
    H = dense.lower_order(64, m, 46)
    check(H >= 83 and sel.need(64, 46, 0) > 18 * 23)
    for t in range(61):
        for q in range(H, 3 * 45 + 2):
            check(debts(64, 46, t, q) > 120, m, t, q)
    return sums65.segments(64, m, 46, 61)


def choices(offers, length, target):
    if not length:
        if target <= 0:
            yield ()
        return
    for i, (amount, pos) in enumerate(offers):
        if length * amount < target:
            break
        for tail in choices(offers[i + 1:], length - 1, target - amount):
            yield (pos,) + tail


def four_spares():
    s, m, n = 45, 49, 64
    H = dense.lower_order(n, m, s)
    check(H == 83)
    tests = 0
    for t in range(63, 67):
        check(H > 132 - t)
        required = sel.need(n, s, sums65.audit_segment.triples(s)[t])
        required -= sums65.shared(t - 44, 88 - t, n - m)
        required -= sum(0 <= t - 2 * i < s and 3 * i != t for i in range(s))
        # All selected ranks and possible completing ranks lie between
        # t-87 and t-1. The last modulus represents literal triples.
        for q in range(H, 178):
            counts = Counter((t - i - j) % q for i, j in combinations(range(s), 2))
            rows = sorted(((v, j) for j, v in counts.items() if j >= s), reverse=True)
            check(sum(v for v, _ in rows[:3]) < required)
            for extra in choices(rows, 4, required):
                check(debts(n, s, t, q, extra) > 120, t, q, extra)
                tests += 1
    print("PASS four necessary spares", tests)


@cache
def spare_span(n, m, x, y, t, g):
    """Width count and exact spare multiplicities for a shifted pair of paths."""
    u, k = x + y, n - m
    lo = min(0, g)
    occupied = set(range(-lo, x - lo)) | set(range(g - lo, g + y - lo))
    S = max(occupied)
    check(len(occupied) == u and S >= 36 and S + 1 - u < min(x, y) - 1)
    total = t + g - 3 * lo
    if 2 * total > 3 * S:
        occupied = {S - i for i in occupied}
        total = 3 * S - total
    H = dense.lower_order(n, m, u)
    check(S < total and H > 3 * S - total)
    tangents = sum(total - 2 * i in occupied and total != 3 * i for i in occupied)
    cap = sums65.shared(total - S, 2 * S - total, k)
    spares = 0
    for q in range(H, max(H, 2 * S + 1) + 1):
        counts = Counter((total - i - j) % q for i, j in combinations(occupied, 2))
        gains = sorted((
            max(0, v - k * (r <= S)) for r, v in counts.items() if r not in occupied
        ), reverse=True)
        spares = max(spares, sum(gains[:m - u]))
    return cap + tangents + (S + 1 - u) * k + spares


def reserve(n, m, x, y, t, j):
    """Ordered deficit including one smooth spare, for just AAB and BBB."""
    u = x + y
    check(n == 64 and m == u + 1)
    pairs, table = dense.completions(x, y)
    deg = [a + b for a, b in zip(table[1, t], table[3, j], strict=True)]
    ordinary = n - u + sum(max(1, 2 * u - n - 1 - a) for a in deg)
    H = dense.lower_order(n, m, u)
    groups = defaultdict(Counter)
    for (p, i), size in pairs.items():
        if any(p + b == kind and 0 <= total - i < side
               for b, side in enumerate((x, y)) for kind, total in ((1, t), (3, j))):
            continue
        # Different parity at equal weight forces coincidence of the paths.
        check(-2 * y < t - j < 2 * x)
        groups[2 * i + p * (t - j)][p % 2] += size
    values, best = sorted(groups), [0]
    for a in values:
        z = best[bisect_right(values, a - H)]
        best.append(max(best[-1], z + max(groups[a].values())))
    return ordinary + max(0, 2 * u - n - 2 * best[-1])


def exclude(m, x, y, t):
    for kind, q, g, keys, need in twopath65.survivors(64, m, x, y, t):
        if kind == "shift":
            check(need > spare_span(64, m, x, y, t, g), m, x, y, t, g, keys)
        else:
            check(kind == "BBB" and len(keys) == 2, m, x, y, t, kind, keys)
            j = next(i for p, i in keys if p == 3)
            check(reserve(64, m, x, y, t, j) > 120, m, x, y, t, j)


@cache
def large(m, limit):
    return tuple(
        (x, u - x, t) for u in range(48, m + 1) for x in range(8, u - 3)
        for t, v in dense.windows(x, u - x).items()
        if v > 181 or not dense.priced(sites(x, u - x, 1, t), limit)
    )


class Prices(Profile):
    def path_prices(self, length, omit_sums):
        check(length == 45)
        dense.path_prices(47, self.limit, 44)
        dense.path_prices(47, self.limit, 45, omit_sums)
        check(max(dense.top(dense.windows(x, 47 - x)) for x in range(8, 44)) <= 181)
        for x, y, t in large(self.m, self.limit):
            exclude(self.m, x, y, t)
            self.rejected += 1

    def paths(self, x, y, a, i, b, j, v, w):
        if self.m not in (48, 49) or (x, y, a, i, b) != (27, 21, 1, 36, 3) or not 28 <= j <= 32:
            super().paths(x, y, a, i, b, j, v, w)
            return
        self.count += 1
        # A sum on the smaller path has no positive unmarked piece.
        check(len(sites(y, 0, 0, j)) == w and dense.priced(sites(y, 0, 0, j), 0))
        check(self.best(v, self.budget, True) <= self.target)
        for _, _, _, keys, _ in twopath65.survivors(64, self.m, x, y, i, (b, j)):
            check(set(keys) == {(1, i), (3, j)})


def primary(m, limit, rejected):
    n = 64
    one, two = 181, 175
    caps = audit.labels.capacities(m, audit.path.circle(n))
    room = audit.K(n, m) // 6
    check(not any(audit.path.full(n, m)))
    omitted = tuple(range(63, 70)) if m == 49 else ()
    skipped = tuple(
        ((x, y, t), 6 * len(sites(x, y, 1, t)) + 66)
        for x, y, t in large(m, limit) if x + y == m
    )
    profile = Prices(n, m, caps, room, limit, limit)
    dense.verify(
        n, m, one, two, limit, 45, middle60.chords, profile=profile,
        max_split=44 if m == 49 else 45, grid=True, omit_sums=omitted,
        aab_limits=skipped, aab_cap=one,
    )
    check(profile.rejected == rejected)
    check(audit.path.class_costs(caps, room, one, two, limit) == 16 * limit)
    print("PASS primary at 64", m, room, limit, profile.count, profile.rejected)


def verify(charges):
    n = 64
    lower = pop.demand(n, *balance65.prices()[48, 5])
    four_spares()
    for m, (limit, rejected) in ROWS.items():
        print("PASS size 46", m, extended(m), arc65.splits(n, m, 46))
        if m == 49:
            print("PASS split at 45", m, arc65.splits(n, m, 45))
        primary(m, limit, rejected)
        rest = pop.secondary(n, m, 48, 5, charges)
        price = limit + 15 + rest
        check(price <= 535 < lower)
        print("PASS near", n, m, price, "gap", lower - price)


if __name__ == "__main__":
    from frontier60 import charges

    verify(charges)
