"""Conditional partial coverage at 60..71. See frontier60.md."""

import csv
from itertools import combinations_with_replacement
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import lcm
from pathlib import Path

import audit72 as audit
import audit_fibre
import deep_cut_64 as large
import descent72 as calc
import middle60
import oval68
import polyfan_side as side
import side_boxes
import polyfan_flex_boxes as marked
from audit_120 import check

# Last unremoved, last one-row, last two-row, first angular.
BANDS = {
    60: (24, 24, 24, 49),
    61: (23, 23, 23, 50),
    62: (23, 23, 23, 50),
    63: (26, 26, 26, 52),
    64: (25, 25, 25, 51),
    65: (25, 25, 25, 53),
    66: (33, 35, 45, 53),
    67: (28, 28, 28, 55),
    68: (32, 34, 44, 54),
    69: (37, 48, 50, 56),
    70: (35, 43, 48, 56),
    71: (35, 47, 50, 57),
}
ISOLATED = {63: (34, 35), 67: (36, 37, 38, 39, 40)}
DEN, TABLE = side.read()
STATS = Counter()
# Sixteenths at lambda=3/2, checked with the small marked boxes.
SMALL = {
    22: (72, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    23: (192, 144, 96, 48, 16, 0, 0, 0, 0, 0, 0, 0),
    24: (360, 312, 264, 216, 168, 120, 72, 0, 0, 0, 0, 0),
    25: (528, 464, 400, 336, 272, 208, 144, 48, 0, 0, 0, 0),
}


def small_check():
    check(tuple((p, r) for p in calc.P[:-1] for r in (0, 3)) == side.COLUMNS)
    for a, target in SMALL.items():
        *_, options, sizes = marked.interval_scan(a)
        cap = max(sizes.values())
        marked.whole_curve(a, options, cap)
        candidates = [(d, s, j - 9) for _, j, d, s in options]
        for (v, j, d, x), (w, k, e, y) in combinations_with_replacement(options, 2):
            if v + w <= cap or v + w + j + k + 6 <= a * (a - 1) // 6:
                candidates.append((d + e, min(6, x + y), j + k - 18))
        values = tuple(
            max([0] + [16 * d + 24 * s - 4 * (p - 48) * h for d, s, h in candidates])
            for p in calc.P[:-1]
        )
        check(values == target, a, values)


@cache
def demand(n):
    f = audit.defect(n)
    return tuple(
        16 * F((n * (n - 1) - 2 * f) * d - x * f - 4 * (f - 3) * e, d)
        for d, x, e in zip(DEN, TABLE["X"], TABLE["E"], strict=True)
    )


@cache
def charges(n, a, U):
    if a < 22 or U < 0:
        return (0,) * len(DEN)
    U = min(U, audit.K(n, a))
    values = calc.cost(n, a, U)
    rates = {}
    for i, p in enumerate(calc.P[:-1]):
        v = audit.price(n, a, U, str(p))
        check(v == values[i], n, a, U, p, v, values[i])
        rates[p] = min(v, side_boxes.bound(a)[i]) if 23 <= a <= 35 else v

    def fee(p, r):
        if r == 0:
            return rates[p]
        if a <= 25:
            return SMALL[a][calc.P.index(p)]
        return min(rates[p] + 144, max(0, rates[48] + 144 - 24 * (p - 48)))

    prices = tuple(fee(*col) for col in side.COLUMNS)
    return oval68.refine(n, a, U, prices, side.COLUMNS)


def cover(n, m, a, top, lo, hi):
    # Removed rows have sizes m and (optionally) a. For any remaining
    # positive charge h, require room*(h-t)^2 > cost*(h-9)*B(t).
    removed = [x for x in (m, a) if x]
    check(all(x >= 26 for x in removed))
    D = lcm(9, *(x - 9 for x in removed))
    A = D // 9 + sum(D // (x - 9) for x in removed)
    B = sum(x * (D // (x - 9)) for x in removed)
    C = n * D - sum(x * x * (D // (x - 9)) for x in removed)

    # D times residual capacity is C + 2Bt - At^2.
    def quote(h):
        U = audit.path.pure(h)
        if m:
            joint = max(
                audit.K(n, m)
                + 3 * i * (h - i)
                + i * (i - 1)
                - 6 * lo
                - (n - m - h + i) * max(0, n - 2 * m - 1)
                for i in range(10)
                if m + h - i <= n
            )
            check(joint == audit.K(n, m) + calc.extra(n, m, h) - 6 * lo)
            U = min(U, joint)
        return charges(n, h, U)

    room = [
        z - x - y
        for z, x, y in zip(demand(n), charges(n, m, 6 * hi), quote(a), strict=True)
    ]
    remaining = [(h, quote(h)) for h in range(22, top + 1)]
    tests = []
    for i, r in enumerate(room):
        if r <= 0:
            continue
        row = []
        for h, v in remaining:
            if v[i] == 0:
                continue
            x = r.numerator * D
            y = r.denominator * v[i] * (h - 9)
            row.append((h, x + A * y, h * x + B * y, h * h * x - C * y))
        tests.append((i, row))

    # Closed dyadic intervals. No sampled value is used to infer coverage.
    def good(row, left, u, s):
        for h, x, y, z in row:
            if u >= s * h:
                return False
            if left * x <= s * y <= u * x:
                if x * z <= y * y:
                    return False
            else:
                t = left if s * y < left * x else u
                if x * t * t - 2 * y * t * s + z * s * s <= 0:
                    return False
        return True

    def visit(left, u, s):
        if left * A >= s * B and C * s * s + 2 * B * left * s - A * left * left < 0:
            return True
        for i, row in tests:
            if good(row, left, u, s):
                # Recheck in the original variables using exact rational endpoints.
                for h, *_ in row:
                    c = remaining[h - 22][1][i] * (h - 9)
                    t = (room[i] * h + F(c * B, D)) / (room[i] + F(c * A, D))
                    for w in (F(left, s), F(u, s), max(F(left, s), min(t, F(u, s)))):
                        cap = (
                            n - w * w / 9 - sum((x - w) ** 2 / (x - 9) for x in removed)
                        )
                        check(w < h and room[i] * (h - w) ** 2 > c * cap)
                STATS["intervals"] += 1
                STATS["quadratics"] += len(row)
                return True
        if s >= 2**13:
            return False
        return visit(2 * left, left + u, 2 * s) and visit(left + u, 2 * u, 2 * s)

    return visit(0, 26, 1)


def exclude(n, m, a, top, lo, hi):
    if (n, m, a) in ((68, 44, 33), (66, 45, 30)) and lo == hi:
        check(top < 22)
        return oval68.joint(n, m, a, lo, demand, charges)
    if cover(n, m, a, top, lo, hi):
        return True
    if lo == hi:
        return False
    mid = (lo + hi) // 2
    return exclude(n, m, a, top, lo, mid) and exclude(n, m, a, top, mid + 1, hi)


def first_large(n):
    return (49, 50, 50, 52)[n - 60] if n < 64 else large.first(n) - int(n in (69, 71))


def lower(n):
    first, one, two, arc = BANDS[n]
    check(
        21 <= first <= one <= two < arc == first_large(n)
        and n - arc >= 9
        and 9 * n < 26**2
    )
    check(cover(n, 0, 0, first, 0, 0), n, first)
    extra = ISOLATED.get(n, ())
    check(all(two < m < arc for m in extra))
    for m in [*range(first + 1, two + 1), *extra]:
        U = min(audit.path.pure(m), audit.K(n, m)) // 6
        if (n, m) == (66, 45):
            check(
                middle60.secondaries(n, m, charges, 0)
                < demand(n)[1] - charges(n, m, 6 * U)[1]
            )
            check(exclude(n, m, 30, 18, 0, U))
            continue
        top = min(m, n - m + 9)
        if m <= one:
            check(exclude(n, m, 0, top, 0, U), n, m)
        else:
            # If the second row is at most 25, allow all remaining rows up
            # to that size. Otherwise remove it and apply inclusion-exclusion.
            check(exclude(n, m, 0, min(25, top), 0, U), n, m, "small")
            for a in range(26, top + 1):
                check(exclude(n, m, a, min(a, n - m - a + 27), 0, U), n, m, a)
    return two + 1


def main():
    STATS.clear()
    audit.weights()
    small_check()
    middle60.verify(demand, charges)
    angular, independent = Counter(), Counter()
    total = 0
    with Path(__file__).with_suffix(".csv").open(encoding="ascii") as source:
        reader = csv.reader(source)
        check(
            next(reader)
            == ["n", "first_open", "last_open", "excluded_inside", "covered", "open"]
        )
        data = [
            (int(n), int(lo), int(hi), extra, int(done), int(left))
            for n, lo, hi, extra, done, left in reader
        ]
    check([r[0] for r in data] == list(range(60, 72)))
    for n, start, end, extra, done, left in data:
        first, arc = lower(n), first_large(n)
        interval = set(range(first, arc))
        removed = {m for size, m in middle60.ROWS if size == n}
        removed.update(ISOLATED.get(n, ()))
        check(removed <= interval)
        remaining = sorted(interval - removed)
        gaps = set(map(int, extra.split("/"))) if extra != "0" else set()
        check(all(h in removed and start < h < end for h in gaps))
        check((start, end) == ((remaining[0], remaining[-1]) if remaining else (0, 0)))
        listed = [m for m in range(start, end + 1) if m not in gaps] if left else []
        check(remaining == listed)
        for m in range(arc, n):
            if n - m <= 2:
                large.near_full(n, m, angular)
            else:
                large.angular(n, m, angular)
                audit_fibre.verify(n, m, independent, large.params(n, m))
        check(left == len(remaining) and done + left == n + 1)
        total += done
        if not remaining:
            print("PASS", n, "all populations", flush=True)
            continue
        print(
            "PASS",
            n,
            "open",
            start,
            "through",
            end,
            f"except {extra}" if gaps else "",
            flush=True,
        )
    for key in ("levels", "arcs", "sizes", "interior"):
        check(angular[key] == independent[key])
    check(not independent["rigid"])
    print("PASS partial coverage", total, "of", sum(n + 1 for n in BANDS))
    print("scalar checks including search", dict(STATS))
    print("angular", dict(angular), "independent", dict(independent))


if __name__ == "__main__":
    main()
