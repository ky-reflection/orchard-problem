"""Sharing chord widths between pencils at n=65. See arc65.md."""

from collections import Counter
from functools import cache
from itertools import combinations

import arc65
import audit72 as audit
import audit_segment
import balance65
import fan_labels_dense_audit as dense
import middle60
import population67 as pop
import selection63 as sel
from audit_120 import check

# First omitted sum, class size, piece and whole primary.
ROWS = {46: (62, 183, 504), 47: (63, 185, 516), 48: (64, 187, 534)}


@cache
def widths(c, g, omit=()):
    counts = Counter(
        (j - i - 1) // 3
        for i, j in combinations(range(c), 2)
        if 0 < c - i - j <= g and c - i - j not in omit
    )
    return tuple(counts.values())


@cache
def shared(c, d, k, q=0, low=(), high=()):
    s = c + d + 1
    best = 0
    one = (2 * d + 1) // 5
    # For multiple literal sums use the actual period q and only
    # negative third lifts. Otherwise g is a clipped integral part.
    if q:
        check(s <= q < 2 * (s - 1))
    for g in ((q - s + 1,) if q else range(d + 1)):
        h = d if q else g
        separate = middle60.layers(c, h, low) + middle60.layers(d, h, high)
        common = widths(c, g, low) + widths(d, g, high)
        prices = [sum(min(a, z) for z in common) for a in range(k + 1)]
        cap = min(2 * g, (s + 18) // 5)
        if q:
            cap = min(cap, (q + 29) // 8)
        for a in range(k + 1):
            first = min(a * ((s + 9) // 4), sum(min(a, z) for z in separate))
            if q:
                # With negative third lifts the middle index drops by
                # at least two in each list. Use the number of levels.
                first = min(first, a * len(separate))
            for b in range(k - a + 1):
                both = first + min(cap * b, prices[b])
                if q or g == d:
                    both = min(both, prices[a + b])
                best = max(best, both + one * (k - a - b))
    return best


def segments(n, m, s, start):
    k = n - m
    end = 3 * (s - 1)
    trivial = (n - s) * (s // 2)
    triples = audit_segment.triples(s)
    check(sel.need(n, s, 0) > trivial)
    multiple = single = 1000
    for t in range(start, end // 2 + 1):
        c, d = t - s + 1, 2 * s - 2 - t
        for q in range(s, end - t + 1):
            marks = (q + 45) // 8
            occ = [
                u for u in range(s, min(m, q) + 1)
                if (n - u) * (2 * u - n + 1) <= audit.defect(n) + 2 * k * marks
            ]
            if not occ:
                continue
            total = sum(triples[z] for z in range(t % q, end + 1, q))
            goal = sel.need(n, s, total)
            smooth = sum(sel.spare(s, t, q)[: max(occ) - s])
            tangents = sum((t - 2 * i) % q < s and (t - 2 * i) % q != i for i in range(s))
            outside = min(k * marks, (k * (q + 39) + tangents) // 8)
            if goal <= smooth + outside:
                check(0 < c <= d and q < 2 * (s - 1))
                outside = min(outside, tangents + shared(c, d, k, q))
            gap = goal - smooth - outside
            check(gap > 0, n, m, s, q, t, gap)
            multiple = min(multiple, gap)
        goal = sel.need(n, s, triples[t])
        if goal > trivial:
            continue
        check(0 < c <= d)
        first = end - t + 1
        smooth = max(
            sum(sel.spare(s, t, q)[: m - s]) for q in range(first, max(first, 2 * s - 1) + 1)
        )
        tangents = sum(0 <= t - 2 * i < s and t != 3 * i for i in range(s))
        gap = goal - smooth - tangents - shared(c, d, k)
        check(gap > 0, n, m, s, t, gap)
        single = min(single, gap)
    return multiple, single


def primary(n, m):
    start, one, limit = ROWS[m]
    if m >= 47:
        print("PASS selection at 47", m, segments(n, m, 47, 0), arc65.splits(n, m, 47))
    print("PASS middle sums at 46", m, segments(n, m, 46, start), arc65.splits(n, m, 46))
    caps = audit.labels.capacities(m, audit.path.circle(n))
    U = audit.K(n, m) // 6
    check(not any(audit.path.full(n, m)))
    omit = tuple(range(start, 136 - start))

    class Narrow(sel.Prices):
        def path_prices(self, length, omit_sums):
            check(length == 46 and omit_sums == omit)
            dense.path_prices(m, limit, 46, omit_sums)

    profile = Narrow(n, m, caps, U, limit, limit)
    dense.verify(
        n, m, one, 181, limit, 46, middle60.chords, profile=profile,
        max_split=46, omitted=tuple((N, 46 - N) for N in range(23, 30)),
        omit_sums=omit, grid=True,
    )
    check(audit.path.class_costs(caps, U, one, 181, limit) == 16 * limit)
    print("PASS primary", m, one, limit, "profiles", profile.count)
    return limit


def verify(charges):
    n = 65
    need = pop.demand(n, *balance65.prices()[48, 5])
    for m in ROWS:
        first = primary(n, m)
        rest = pop.secondary(n, m, 48, 5, charges)
        bill = first + 15 + rest
        check(bill == 600 < need)
        print("PASS shared widths", n, m, first, rest, bill, "gap", need - bill)


if __name__ == "__main__":
    import frontier60

    verify(frontier60.charges)
