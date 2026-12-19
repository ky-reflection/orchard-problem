"""Final four populations at 65. See twopath65.md."""

from functools import cache

import arc65
import audit72 as audit
import balance65
import fan_labels_dense_audit as dense
import middle60
import population67 as pop
import selection63 as sel
import sums65
import triplet65
import twopath65
from audit_120 import check
from pair_profile import Profile, sites

# Class, two-class cutoff, unmarked piece and whole, costly AAB models.
ROWS = {49: (190, 190, 546, 3), 50: (190, 190, 558, 29),
        51: (198, 190, 570, 67), 52: (198, 192, 576, 142)}
OMIT = tuple(range(61, 78))


@cache
def exceptions(m, limit):
    return tuple(
        (x, u - x, t) for u in range(49, m + 1) for x in range(8, u - 3)
        for t in dense.windows(x, u - x)
        if not dense.priced(sites(x, u - x, 1, t), limit)
    )


class Prices(Profile):
    def path_prices(self, length, omit_sums):
        check(length == 47 and omit_sums == OMIT)
        dense.path_prices(48, self.limit, 46)
        dense.path_prices(48, self.limit, 47, OMIT)
        for x, y, t in exceptions(self.m, self.limit):
            twopath65.exclude(self.n, self.m, x, y, t, even_only=self.m == 49)
            self.rejected += 1

    def paths(self, x, y, a, i, b, j, v, w):
        self.count += 1
        if min(v, w) < 24:
            return
        for u, z, p, t in ((v, w, a, i), (w, v, b, j)):
            model = sites(x, y, p, t)
            check(len(model) == u)
            if self.fits(u, z, [model]):
                continue
            check(a != b and 1 in (a, b))
            anchor, other = (i, (b, j)) if a == 1 else (j, (a, i))
            for row in twopath65.survivors(self.n, self.m, x, y, anchor, other):
                # A third profitable class would need these very paths.
                check(x + y + 4 > self.m)
                for c, s in row[3]:
                    if (c, s) not in ((a, i), (b, j)):
                        check(len(sites(x, y, c, s)) < 24, x, y, row)
                check(self.fits(u, z, [model], True), self.m, x, y, u, z)
                self.two += 1


def primary(m, one, two, limit, rejected):
    n = 65
    caps = audit.labels.capacities(m, audit.path.circle(n))
    budget = audit.K(n, m) // 6
    check(not any(audit.path.full(n, m)))
    profile = Prices(n, m, caps, budget, limit, limit)
    # The shorter AAA check also prices padded AAB domains at size m.
    # Exempt only domains explicitly revisited at every size above 48.
    skipped = tuple(
        ((x, y, t), 6 * len(sites(x, y, 1, t)) + 66)
        for x, y, t in exceptions(m, limit) if x + y == m
    )
    large = 0
    if m == 52:
        for u in range(12, m + 1):
            for x in range(8, u - 3):
                for t, v in dense.windows(x, u - x).items():
                    if v > one:
                        twopath65.exclude(n, m, x, u - x, t)
                        large += 1
        check(large == 48)
    dense.verify(
        n, m, one, two, limit, 47, middle60.chords, profile=profile,
        max_split=46, grid=True, omit_sums=OMIT, aab_limits=skipped,
        aab_cap=one if m == 52 else None,
    )
    if m == 52:
        triplet65.verify()
        check(triplet65.cost(profile, one, two) <= limit)
        two = 172
    check(audit.path.class_costs(caps, budget, one, two, limit) == 16 * limit)
    check(profile.rejected == rejected)
    print("PASS primary", m, budget, limit, "profiles", profile.count,
          "two only", profile.two, "AAB", profile.rejected, large)
    return limit


def verify(charges):
    n = 65
    need = pop.demand(n, *balance65.prices()[48, 5])
    for m, row in ROWS.items():
        print("PASS selected 48", m, sel.segments(n, m, 48), sel.split(n, m, 48, grid=True))
        print("PASS selected 47", m, sums65.segments(n, m, 47, 61), arc65.splits(n, m, 47))
        marked = primary(m, *row) + 15
        if m == 49:
            check(set(exceptions(m, 546)) == {(30, 19, 38), (31, 18, 38), (31, 18, 39)})
            for x, y, t in exceptions(m, 546):
                check(y < x and 3 * (y - 3) < 2 * (x - 1))
                check(all(3 <= s <= 3 * x - 6 for s in (t - y, t + x)))
            marked = max(marked, primary(m, 190, 190, 552, 0) + 10)
        rest = pop.secondary(n, m, 48, 5, charges)
        bill = marked + rest
        check(2 * bill <= 1203 < 2 * need)
        print("PASS final", n, m, marked, rest, bill, "gap", need - bill)


if __name__ == "__main__":
    from frontier60 import charges

    verify(charges)
