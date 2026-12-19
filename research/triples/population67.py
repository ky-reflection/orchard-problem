"""Conditional exclusion of all remaining populations at n = 66 and 67."""

from fractions import Fraction as F
from functools import cache
from math import comb

import audit72 as audit
import faces67
import fan_labels_dense_audit as dense
import half66
import middle60
import oval_ends
import polyfan_rim as rim
import polyfan_side as side
import tracks68
from audit_120 import check
from pair_profile import Profile, no_mixed, sites

SIZES = {66: range(48, 53), 67: range(44, 55)}
# One class, pair cutoff, one piece, unmarked primary.
CAPS = {
    49: (210, 210, 630, 630),
    50: (210, 214, 630, 636),
    51: (210, 214, 630, 642),
    52: (210, 215, 666, 666),
    53: (216, 218, 678, 678),
    54: (226, 214, 678, 702),
}


def split(n, m):
    k, extra = n - m, m - 49
    check(tracks68.need(0, n) > (n - 49) * 24)
    least = 10000
    for N in range(25, 49):
        x = 49 - N
        tau = min(sum((2 * i + j) % N < x for i in range(N)) for j in (0, 1))
        mixed = (N * x - tau) // 2
        closed = tracks68.need(mixed + comb(x, 2) // 3, n)
        if closed > (n - 49) * 24:
            continue
        if tracks68.closed(m, 49, N, n):
            check(closed > k * ((2 * N + 45) // 8) + extra * 24, n, m, N)
        check(x >= 4)
        choices = list(middle60.options(N, x, 1))
        maximum = max(p + q for p, q, d in choices)
        cap = k * maximum + extra * (N // 2)
        if N in (28, 30):
            large = [(p, q, d) for p, q, d in choices if p + q > 15]
            if N == 28:
                check(large == [(9, 7, 0)] and not list(oval_ends.endpoints(N, x, 9, 7, 0)))
                cap = 15 * k + extra * (N // 2)
            else:
                check(large == [(8, 8, 1)])
                ends = {
                    z
                    for pair in oval_ends.endpoints(N, x, 8, 8, 1)
                    for z, e in pair
                    if e == 0
                }
                check(ends == {-3, -2, -1, 11, 12, 13})
                for s in (0, 1):
                    check(sum((2 * i + z - s) % N == 0 for i in range(N) for z in ends) <= 8)
                cap = 15 * k + 8 + extra * (N // 2)
        gap = tracks68.need(mixed, n) - cap
        check(gap > 0, n, m, N, gap)
        least = min(least, gap)
    return least


class Prices(Profile):
    def path_prices(self, length, omit_sums):
        check(not omit_sums and length <= 48)
        dense.path_prices(min(self.m, 52), self.limit, length)
        for u in range(53, self.m + 1):
            for x in range(8, u - 3):
                y = u - x
                for t in dense.windows(x, y):
                    if not dense.priced(sites(x, y, 1, t), self.limit):
                        no_mixed(self.n, self.m, x, y, t)
                        self.rejected += 1


def primary(n, m):
    one, two, piece, total = CAPS[m]
    gaps = tracks68.segments(m, n), split(n, m)
    check(not any(audit.path.full(n, m)))
    caps = audit.labels.capacities(m, audit.path.circle(n))
    budget = audit.path.budget(n, m, 0) // 6
    profile = Prices(n, m, caps, budget, piece, total)
    dense.verify(
        n, m, one, two, piece, 48, middle60.chords, profile=profile, max_split=48
    )
    check(audit.path.class_costs(caps, budget, one, two, piece) == 16 * total)
    check(profile.rejected == {53: 24, 54: 88}.get(m, 0))
    print("PASS ranks and splits", n, m, gaps, "profiles", profile.count, "AAB", profile.rejected)
    return total


def demand(n, x, e):
    return n * (n - 1) - audit.defect(n) * (2 + x + 4 * e) + 12 * e


@cache
def high(n, p, r2=3):
    source = rim if r2 == 3 else half66
    den, table = side.read(source.TABLE, source.COLUMNS)
    i = source.COLUMNS.index((p, r2))
    x, e, a = (F(table[k][i], den[i]) for k in ("X", "E", "A"))
    least = reserve(n, p, x, e, a)
    print("PASS high-line reserve", n, p, r2, demand(n, x, e), "+", least)
    return demand(n, x, e) + least


def reserve(n, p, x, e, a):
    check(comb(14, 2) > audit.defect(n))
    least = 10000
    for r in range(4, 14):
        V = r * (n - r) // 2
        credit = (x + 4 * e) * comb(r, 2) + 4 * e * (r - 3) - 2 * r * a
        for v in range(8, V + 1):
            j = min(w + (2 * v + w - 1) // w for w in range(2, r - 1))
            rate = F(max(0, 24 * v - p * (j - 9) - 168), 4 * v)
            least = min(least, credit - V * rate)
    check(least > 0)
    return least


def secondary(n, m, p, r, charges, maximum=None, *, common_nine=False):
    """All decreasing prefixes. A failed depth check never truncates the search."""
    k = n - m
    index = side.COLUMNS.index((p, 3))
    rates = {a: charges(n, a, audit.path.pure(a))[index] for a in range(22, k + 10)}
    if r == 5:
        check(p == 48)
        rates = {a: b + 96 for a, b in rates.items()}
        rates.update({21: 24, 22: 120, 23: 256})
    rates = {a: b for a, b in rates.items() if b and a <= k + 9}
    check(rates and 9 * k <= (min(rates) - 9) * m)

    @cache
    def load(s, v):
        return sum(i // s for i in range(v))

    states = {(maximum if maximum is not None else k + 9, 0, 0): 0}
    best = q = 0
    while states:
        q += 1
        check(q <= 100, n, m, p, r)
        after = {}
        for (last, size, small), amount in states.items():
            for a, rate in rates.items():
                if a > last:
                    continue
                total, b = size + a, small + (a == 21)
                pairs = load(m, 9 * q) + load(k, total - 9 * q)
                if pairs + (0 if common_nine else comb(b, 2)) > 9 * comb(q, 2):
                    continue
                state = a, total, b
                after[state] = max(after.get(state, 0), amount + rate)
                best = max(best, amount + rate)
        states = after
    return F(best, 16)


def verify(charges):
    prices = dict(zip(faces67.COLUMNS, faces67.verify(), strict=True))
    for n, sizes in SIZES.items():
        for m in sizes:
            p, r = (50, 3) if m <= 45 else (48, 5)
            if m >= 49:
                first = primary(n, m) + 9
            else:
                i = side.COLUMNS.index((p, 3))
                first = F(charges(n, m, audit.K(n, m))[i], 16)
            old = secondary(n, m, p, 3, charges)
            check(first + old < high(n, p), n, m, first, old)
            rest = secondary(n, m, p, r, charges)
            total = first + 3 * (r - 3) + rest
            lower = demand(n, *prices[p, r])
            check(total < lower, n, m, total, lower)
            print("PASS faces", n, m, "high", first + old, "ordinary", total, "gap", lower - total)


if __name__ == "__main__":
    import corner68
    import frontier60

    tracks68.small_prices()
    corner68.price23()
    verify(frontier60.charges)
