"""One claim in the interior of a gap. See gaps62.md."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations

import centres62 as c
import cross61
import exclusive68 as ex
import narrow62
import pivots62
import six62
import tiers61
from audit_120 import check

# Each entry improves a width below the one-sided interval ceiling.
LEVELS = ((119, 39), (124, 40), (128, 41), (132, 42), (136, 43))


def width(v):
    return max([tiers61.width(v)] + [h for a, h in LEVELS if v >= a])


def splits():
    for length in range(17, 22):
        n = 42 - length
        mixed = min(
            sum((t - a - b) % n < length for a, b in combinations(range(n), 2))
            for t in (0, 1)
        )
        path = min(
            sum(sum(u) % n == t for u in combinations(range(length), 3))
            for t in range(n)
        )
        check(mixed + path > 220)
        if length <= 18:
            check(3 * (length - 3) < 2 * n)
        print("PASS no occupied flex", length, n, mixed, path)


def limits(kind, t):
    if kind == "rank":
        t = min(t, 123 - t)
        return 340 if t < 54 else 351 if t <= 55 else 367
    if kind == "split":
        return 340 if t < 14 else 351 if t == 14 else 367
    return 340


def intervals(m):
    big = m == 42
    floor = 550 if big else 62
    first = 100 if big else 43
    peak = 153 if big else 61
    for v in range(21, peak + 1):
        for j in range(tiers61.width(v), 3 * v + 1):
            if v < first or tiers61.raw(v, j) + 36 <= floor:
                check(j >= width(v))
                check(six62.price(v, j) + 36 <= (340 if big else 67))
    for kind, t, data in c.boxes.domains(m, pairs=False):
        if kind == "circle" or len(data) < first:
            continue
        check(len(data) <= peak)
        for mask, j in c.choices(data, floor, 6):
            v = mask.bit_count()
            check(j >= width(v))
            if v < first:
                continue
            cap = 67
            marks = 6
            if big:
                key = t[0] if kind == "split" else t
                cap = min(limits(kind, key), (701 + j - 9) // 2)
            if six62.price(v, j) + 36 <= cap:
                continue
            check(m != 27)
            box = [u for i, u in enumerate(data) if mask >> i & 1]
            if kind == "rank":
                marks = pivots62.path(m, t, box)
            if big and kind == "split" and t[0] >= 17:
                marks = 2 if t[0] <= 18 else 3
            narrow62.test_box(
                box,
                j,
                cap,
                marks,
                (kind, t),
                low=21,
                m=m,
                price=six62.price,
                unit=6,
                actual=True,
            )
    print("PASS gap intervals", m)


def paths():
    ex.dense.path_prices(42, 324, 0)
    for m in (28, 29):
        for x in range(8, m - 3):
            y = m - x
            for t in range((2 * x + y - 3) // 2 + 1):
                pts = [
                    (a, b, t - a - b)
                    for a, b in combinations(range(1, x - 1), 2)
                    if b - a >= 3 and 1 <= t - a - b < y - 1
                ]
                if len(pts) < 43:
                    continue
                for mask, j in c.choices(pts, 62, 6):
                    b = six62.price(mask.bit_count(), j)
                    if b + 36 <= 67:
                        continue
                    check(17 <= x <= 20 and y <= 12)
                    check(3 * (y - 3) < 2 * (x - 1))
                    check(b + 18 <= 67)
    for m, peak, cap in ((29, 44, 67), (42, 108, 340)):
        for x in range(2, m - 9):
            for y in range(2, m - 7 - x):
                z = m - 6 - x - y
                for t in range(m):
                    check(
                        sum(0 <= t - i - j < z for i in range(x) for j in range(y))
                        <= peak
                    )
        check(max(six62.price(v, tiers61.width(v)) for v in range(21, peak + 1)) <= cap)


def degrees():
    for kind, t, _, _, d in ex.models(42, 324):
        cap = limits(kind, t if kind == "rank" else t[1])
        check(cap <= 340 or d > 403)
        check(cap <= 351 or d > 444)
    check(all(d > 403 for _, _, _, _, d in ex.models(41, 324)))
    check(all(d > 403 for b, _, d in ex.exceptions(62, 41) if b > 324))
    check(ex.audit.K(62, 42) == 1320)
    check(not ex.audit.path.full(62, 42)[8])
    for v in range(21, 154):
        for j in range(tiers61.width(v), 3 * v + 1):
            if 6 * v - 12 * j + 66 <= 324:
                check(six62.price(v, j) + 36 <= 340)
    print("PASS low exclusive degrees")


def several():
    for m, S in ((28, 60), (29, 66), (42, 178)):
        ex.dense.verify(62, m, 153, S, 500, m, ex.middle60.chords)
    for m in (28, 29):
        check(ex.audit.path.pure(m) // 6 - 57 <= 69)
        check(ex.audit.labels.capacities(m, 27)[-1] <= 64)
    for vs in cross61.sums(77, 21):
        v = sum(vs)
        if v > 66:
            check(v + 57 >= 117)
        cost = sum(six62.price(u, tiers61.width(u)) for u in vs) + 36
        if v <= 66:
            check(cost <= 67)
        elif v <= 70:
            check(cost <= 76)
        else:
            check(cost - 12 <= 91)
    check(ex.audit.labels.capacities(42, 32)[-1] <= 153)

    @cache
    def expense(v):
        return min(
            c.boxes.expansion(i) + c.boxes.expansion(v - i) for i in range(21, v - 20)
        )

    for v in range(21, 221):
        check(c.boxes.expansion(v) >= v + 19)
        if v >= 42:
            check(c.boxes.expansion(v) <= expense(v))
    for vs in cross61.sums(178, 21):
        v = sum(vs)
        spend = (
            c.boxes.expansion(v)
            if v <= 153
            else expense(v)
            if len(vs) > 2
            else sum(map(c.boxes.expansion, vs))
        )
        if spend > 220:
            continue
        lo = sum(six62.price(u, width(u)) for u in vs) + 36
        hi = sum(tiers61.raw(u, width(u)) for u in vs) + 72
        check(lo <= 367 and hi <= 701, vs, lo, hi)
        check(spend > 208 or lo <= 351, vs, spend, lo)
        check(spend > 194 or lo <= 340, vs, spend, lo)
    print("PASS several pieces at 42")


def secondary():
    check(ex.audit.path.full(62, 28)[8] <= 31 * 16)
    for k, t, x in c.boxes.domains(29, pairs=False):
        if k != "circle":
            continue
        h = t[0]
        limit = {27: 54, 28: 66, 29: 84}.get(h, 36)
        check(ex.price(tuple(x), 0) <= limit)
    for v in range(21, 78):
        for j in range(tiers61.width(v), 3 * v + 1):
            for limit, marks, cap in (
                (36, 6, 67),
                (54, 6, 76),
                (66, 3, 76),
                (84, 4, 91),
            ):
                if 6 * v - 12 * j + 66 <= limit:
                    check(six62.price(v, j) + 6 * marks <= cap)
    for a in range(27, 30):
        for k in range(a - 20, 10):
            x, y, z = 42 - k, a - k, 20 - a + k
            E = (41 * x + (a - 1) * y + 58 - (x - z) * y) // 2
            check(E - 216 <= 444)
            if a == 29:
                check(E - 252 <= 403)
    check((444 + 180) // 3 == 208 and (403 + 180) // 3 == 194)
    print("PASS circle degrees")


def verify():
    low, high = six62.local(62)
    splits()
    for m in (27, 28, 29, 42):
        intervals(m)
    paths()
    degrees()
    several()
    secondary()
    check(tiers61.packed(last=26, n=62, primary=42) == 72)
    check(F(701 + 75, 2) < high)
    check(max(367 + 67, 351 + 76, 340 + 91) < low)
    print("PASS gap comparison", low - 434, high - 388)


if __name__ == "__main__":
    verify()
