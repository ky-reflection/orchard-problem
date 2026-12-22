"""Degree dependent piece bounds at 39 and 31. See tiers61.md."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb

import centres62 as c
import cross61
import exclusive68 as ex
import narrow62
import outer64
import packs62
import pivots62
import rates61
import six62
import slope61
from audit_120 import check

# In half units. A charge above the first entry requires a full circle.
SMALL = {
    22: (0, 6),
    23: (10, 24),
    24: (24, 36),
    25: (42, 54),
    26: (57, 66),
    27: (75, 126),
}


def raw(v, j):
    return rates61.price(54, v, j)


def short():
    for m in range(21, 28):
        small, large = SMALL.get(m, (0, 0))
        for kind, t, pts in c.boxes.domains(m, pairs=False):
            if len(pts) < 21:
                continue
            marks = 6
            target = small
            if kind == "circle":
                if t[0] != m or t[1] > int(m % 3 == 0):
                    continue
                target = large
                marks = min(
                    6,
                    sum(
                        (z + 2 * e - t[1]) % m == 0
                        and (3 * z - t[1] + 3) % m <= 6
                        and (z - e) % m not in (0, 1, m - 1)
                        for z in range(m)
                        for e in range(m)
                    ),
                )
            for box, j in outer64.corners(pts, 21):
                narrow62.test_box(
                    list(box),
                    j,
                    target,
                    marks,
                    (kind, t),
                    low=21,
                    m=m,
                    price=raw,
                    unit=12,
                )
                if kind == "circle" and t == (24, 0):
                    narrow62.test_box(
                        [p for p in box if p != (0, 0, 0)],
                        j,
                        small,
                        marks,
                        low=21,
                        price=raw,
                        unit=12,
                    )
        if m < 24:
            continue
        S = {24: 41, 25: 45, 26: 53, 27: 55}[m]
        ex.dense.verify(61, m, 200, S, 500, m, ex.middle60.chords)
        U = ex.audit.path.pure(m) // 6
        check(3 * c.boxes.expansion(21) > U)
        peak = {24: 40, 25: 46, 26: 51, 27: 57}[m]
        check(ex.audit.labels.capacities(m, m - 1)[-1] <= peak)
        for vs in cross61.sums(max(S, peak), 21):
            if sum(vs) > peak and sum(map(c.boxes.expansion, vs)) > U:
                continue
            check(sum(raw(v, width(v)) for v in vs) + 72 <= small)
        for vs in cross61.sums(ex.audit.labels.capacities(m, m)[-1], 21):
            check(
                sum(raw(v, width(v)) for v in vs) + 12 * {24: 3, 25: 4, 26: 3, 27: 6}[m]
                <= large
            )
    for vs in cross61.sums(46, 21):
        check(sum(raw(v, width(v)) for v in vs) + 72 <= SMALL[24][0])
    for n in (11, 12, 13):
        V = n * (n - 5) // 2
        last = 9 + (12 * V - 12) // 27
        pts = [
            (q, q + d, -2 * q - d)
            for q in range((last - 1) // 2)
            for d in range(3, n - 2)
        ]
        check(last < 4 * n)
        for box, j in outer64.corners(pts, 21):
            check(raw(min(len(box), V), j) + 72 <= SMALL[2 * n][0])
    print("PASS smaller secondaries at six")


def width(v):
    return 18 if v == 21 else slope61.grid(v)


@cache
def packed(q=0, h=0, b=0, z=0, last=27, *, n=61, primary=39):
    load = packs62.load(primary, 9 * q) + packs62.load(n - primary, h - 9 * q)
    if load + comb(b, 2) - comb(z, 2) > 9 * comb(q, 2):
        return -10000
    check(q < 30)
    return max(
        [0]
        + [
            v + packed(q + 1, h + m, b + i, z + i * (m == 22), m, n=n, primary=primary)
            for m in range(22, last + 1)
            for i, v in enumerate(SMALL[m])
            if v and (m, i) != (27, 1)
        ]
    )


def costs(m, kind, t):
    if m == 38:
        return 266, 530
    if m == 31:
        if kind == "rank":
            return (88 if t <= 41 or t >= 49 else 97 if t in (42, 48) else 104), 0
        return (97 if t in (11, 14) else 104 if t in (12, 13) else 88), 0
    if kind == "rank":
        return (276 if 54 <= t <= 60 else 266 if t <= 51 or t >= 63 else 269), (
            537 if 55 <= t <= 59 else 530
        )
    return (
        285 if t in (16, 17) else 276 if t in (15, 18) else 266 if t <= 13 else 269
    ), (537 if t in (16, 17, 18) else 530)


def windows(m):
    threshold = 105 if m == 31 else 440
    for v in range(21, 73 if m == 31 else 129):
        for j in range(width(v), 3 * v + 1):
            if v < 45 or raw(v, j) + 36 <= threshold:
                check(six62.price(v, j) + 36 <= (88 if m == 31 else 266))
                if m != 31:
                    check(raw(v, j) + 72 <= 530)
    for kind, key, pts in c.boxes.domains(m, pairs=False):
        if kind == "circle" or len(pts) < 45:
            continue
        t = key[0] if kind == "split" else key
        for mask, j in c.choices(pts, threshold, 6):
            box = [p for i, p in enumerate(pts) if mask >> i & 1]
            for p, cap in zip((52, 54), costs(m, kind, t)):
                if p == 52:
                    cap *= 2
                if not cap or rates61.price(p, len(box), j) + 72 <= cap:
                    continue
                check(kind in ("rank", "split"))
                bound = (
                    pivots62.path(m, t, box)
                    if kind == "rank"
                    else pivots62.split(key, box)
                )
                narrow62.test_box(
                    box,
                    j,
                    cap,
                    bound,
                    (kind, key),
                    m=m,
                    price=lambda v, h: rates61.price(p, v, h),
                    unit=12,
                    actual=True,
                )
    print("PASS full length intervals", m)


def paths():
    for m in (31, 39):
        for x in range(8, m - 3):
            y = m - x
            for t in range((2 * x + y - 3) // 2 + 1):
                pts = [
                    (a, b, t - a - b)
                    for a, b in combinations(range(1, x - 1), 2)
                    if b - a >= 3 and 1 <= t - a - b < y - 1
                ]
                if len(pts) < 45:
                    continue
                if m == 31:
                    for z, j in c.choices(pts, 105, 6):
                        bill = six62.price(z.bit_count(), j)
                        if bill + 36 > 88:
                            check(18 <= x <= 22)
                            check(bill + (24 if x == 18 else 12) <= 88)
                elif not ex.dense.priced(tuple(pts), 222):
                    deg = [0] * m
                    for a, b in combinations(range(x), 2):
                        if 0 <= t - a - b < y:
                            for i in (a, b, x + t - a - b):
                                deg[i] += 1
                    check(sum(sorted(deg)[:-9]) > 298)
    print("PASS two actual paths")


# Degree ceiling, nominal ceiling, maximum single class and piece sum cap.
PRIMARY = (
    (298, 156, 128, 247),
    (328, 166, 128, 256),
    (370, 180, 128, 266),
    (380, 183, 128, 269),
    (385, 185, 128, 276),
    (600, 190, 128, 285),
)
SECOND = (
    (212, 115, 72, 88),
    (217, 117, 72, 97),
    (227, 120, 72, 104),
    (269, 134, 77, 107),
    (299, 144, 85, 115),
    (600, 145, 92, 126),
)


def circle31():
    points = next(
        x
        for k, t, x in c.boxes.domains(31, pairs=False)
        if k == "circle" and t == (31, 0)
    )
    widths = {v: width(v) if v < 50 else 50 for v in range(21, 93)}
    for z, j in c.choices(points, -600, 6):
        for v in range(50, z.bit_count() + 1):
            widths[v] = min(widths[v], j)
    check(all(raw(v, 49) + 36 > -600 for v in range(50, 93)))
    check(max(six62.price(v, w) for v, w in widths.items()) + 24 <= 126)
    return widths


def multiple():
    widths = circle31()
    for m, records in ((31, SECOND), (39, PRIMARY)):
        S = ex.LIMITS[61, m][1]
        for v in range(21, 191):
            check(c.boxes.expansion(v) >= v + 19)
            for i in range(21, v - 20):
                check(width(v) <= width(i) + width(v - i))
        for degree, U, peak, target in records:
            check(
                U
                >= min(
                    ex.audit.path.pure(m) // 6,
                    ex.audit.K(61, m) // 6,
                    (degree + 9 * ((m - 1) // 2)) // 3,
                )
            )
            for vs in cross61.sums(max(S, peak, U - 57), 21):
                v = sum(vs)
                if v + width(v) + 3 > U:
                    continue
                if len(vs) == 2 and v > peak:
                    if v > S or sum(map(c.boxes.expansion, vs)) > U:
                        continue
                cost = sum(six62.price(z, width(z)) for z in vs) + 36
                if m == 31 and v > 80 and len(vs) == 2:
                    if v <= 85:
                        cost -= 12
                    else:
                        cost = sum(six62.price(z, widths[z]) for z in vs) + 24
                check(cost <= target, m, degree, vs, cost)
            if m == 39:
                for vs in cross61.sums(S, 21):
                    if (
                        len(vs) == 2
                        and sum(vs) > peak
                        and sum(map(c.boxes.expansion, vs)) > U
                    ):
                        continue
                    check(sum(raw(z, width(z)) for z in vs) + 72 <= 537)
    for vs in cross61.sums(146, 21):
        if len(vs) == 2 and sum(vs) > 128 and sum(map(c.boxes.expansion, vs)) > 184:
            continue
        check(sum(raw(z, width(z)) for z in vs) + 72 <= 530)
    print("PASS several-piece comparisons")


def degrees():
    for m, base, records in ((31, 0, SECOND), (39, 222, PRIMARY)):
        for kind, key, amount, u, d in ex.models(m, base):
            if m == 31 and amount <= 48:
                continue
            t = key if kind == "rank" else key[1]
            p, r = costs(m, kind, t)
            if m == 39:
                check(d > 328)
                check(d > 382 or r <= 530)
            check(
                p <= next(cap for lim, _, _, cap in records if d <= lim),
                m,
                kind,
                key,
                d,
                p,
            )
    check(all(d > 298 for _, _, _, _, d in ex.models(38, 222)))
    check(min(d for b, _, d in ex.exceptions(61, 38) if b > 222) > 298)
    ex.dense.path_prices(38, 222, 0)
    for v in range(21, 129):
        for j in range(width(v), 3 * v + 1):
            b = 6 * v - 12 * j + 66
            for lower, cap in (
                (48, 88),
                (54, 88),
                (66, 97),
                (84, 104),
                (222, 247),
                (246, 256),
            ):
                if b <= lower:
                    check(six62.price(v, j) + 36 <= cap)
            if b <= 246:
                check(raw(v, j) + 72 <= 530)
    for k, t, x in c.boxes.domains(31, pairs=False):
        if k == "circle" and t[0] in (28, 29):
            check(ex.price(tuple(x), 0) <= (66 if t[0] == 28 else 84))
        if k == "circle" and t[0] == 30:
            check(ex.price(tuple(x), 0) <= 108)
    check(
        all(
            six62.price(v, j) + 18 <= 115
            for v in range(21, 86)
            for j in range(width(v), 3 * v + 1)
            if 6 * v - 12 * j + 66 <= 108
        )
    )


def joined():
    for a in (28, 29, 30):
        best = 0
        for k in range(a - 22, 10):
            x, y, z = 39 - k, a - k, 22 - a + k
            E = (38 * x + (a - 1) * y + 57 - (x - z) * y) // 2
            for u, d, p in ex.offers(61, 39):
                for w, e, q in ex.offers(61, a):
                    if a >= 29:
                        w = max(w, 117)
                        e = max(e, 3 * w - 126)
                    if d + e > E or 6 * (u + w) > 1143 + k * (3 * a - 2 * k - 1):
                        continue
                    best = max(best, slope61.fee(p) + slope61.fee(q))
        bill = F(best + 3 * 28 * (a == 28), 20)
        check(0 < bill < F(4368229, 11625))
        print("PASS two-row rate", a, bill)


def verify():
    low, high = six62.local(61)
    short()
    check(packed() == 117)
    check(F(537 + 117, 2) < high)
    check(265 + 63 < high)
    for k in range(5, 10):
        check(
            (38 * (39 - k) + 26 * (27 - k) + 57 - (39 - k - (k - 5)) * (27 - k)) // 2
            <= 598
        )
    check(ex.audit.K(61, 39) == 1143)
    for m in (31, 38, 39):
        windows(m)
    paths()
    multiple()
    degrees()
    joined()
    check(285 + 87 < low)
    check(ex.audit.path.circle(61) <= 32)
    check(ex.side_boxes.bound(32)[0] <= 150 * 16)
    check(598 == (38 * 30 + 30 * 22 + 57 - 30 * 22) // 2)
    for e in range(599):
        p = next(cap for lim, _, _, cap in PRIMARY if 598 - e <= lim)
        q = next(cap for lim, _, _, cap in SECOND if e <= lim)
        check(p + q <= 373 < low, e, p, q)
    print("PASS exclusive degree totals", low - 373, high - 328)


if __name__ == "__main__":
    verify()
