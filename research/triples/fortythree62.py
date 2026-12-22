"""Close the 43-smooth population at 62. See split43.md."""

from itertools import combinations

import centres62
import cross61
import deletion64
import exclusive68 as ex
import six62
import tiers61
import tracks68
from audit_120 import check


def width(v):
    return max(
        [tiers61.width(v)]
        + [j for i, j in ((125, 40), (128, 41), (132, 42), (136, 43)) if v >= i]
    )


def intervals():
    for v in range(21, 154):
        for j in range(tiers61.width(v), 3 * v + 1):
            if v < 100 or tiers61.raw(v, j) + 36 <= 550:
                check(j >= width(v))
                check(six62.price(v, j) + 36 <= 358)
                check(tiers61.raw(v, j) + 72 <= 701)
            if 6 * v - 12 * j + 66 <= 324:
                check(six62.price(v, j) + 36 <= 340 and tiers61.raw(v, j) + 72 <= 701)
    for x in range(8, 40):
        y = 43 - x
        for t in range((2 * x + y - 3) // 2 + 1):
            pts = [
                (i, j, t - i - j)
                for i, j in combinations(range(1, x - 1), 2)
                if j - i >= 3 and 1 <= t - i - j < y - 1
            ]
            if len(pts) < 100:
                continue
            for mask, j in centres62.choices(pts, 550, 6):
                v = mask.bit_count()
                check(
                    j >= width(v)
                    and six62.price(v, j) + 36 <= 358
                    and tiers61.raw(v, j) + 72 <= 701,
                    x,
                    t,
                    v,
                    j,
                )
    for kind, t, pts in ex.boxes.domains(43, pairs=False):
        if kind in ("repeat", "separate"):
            check(ex.dense.priced(tuple(pts), 324))
            if len(pts) >= 100:
                for mask, j in centres62.choices(pts, 550, 6):
                    check(j >= width(mask.bit_count()))
    for x in range(2, 34):
        for y in range(2, 36 - x):
            z = 37 - x - y
            for t in range(38):
                check(
                    sum(0 <= t - i - j < z for i in range(x) for j in range(y)) <= 114
                )
    check(max(six62.price(v, tiers61.width(v)) + 36 for v in range(21, 115)) <= 358)
    check(ex.audit.path.circle(62) <= 32)
    check(not ex.audit.path.full(62, 43)[8])
    print("PASS intervals through 43")


def deleted():
    for x in range(17, 22):
        check(not tracks68.closed(43, 42, 42 - x, 62))
    low = 1000
    for t in range(56, 62):
        low = min(low, deletion64.surviving(42, deletion64.ranks(42, t)))
    for x in range(15, 22):
        for i in range(2):
            low = min(low, deletion64.surviving(42, deletion64.split(42 - x, x, i)))
    for h in (27, 28):
        check(2 * (611 - low - h * (h - 3) // 6) + 58 < h * (62 - h))
    print("PASS outside large circle", low)


class Exceptions:
    def path_prices(self, length, omit):
        check(length == 42 and not omit)
        ex.dense.path_prices(43, 500, 42)

    def split(self, N, x, a, b):
        check((N, x, a, b) in ((20, 20, 135, 21), (21, 19, 136, 18)))


def several():
    ex.dense.verify(
        62,
        43,
        153,
        153,
        500,
        42,
        ex.middle60.chords,
        profile=Exceptions(),
        max_split=42,
        grid=True,
    )
    check(ex.audit.K(62, 43) // 6 == 231)
    for v in range(21, 154):
        check(centres62.boxes.expansion(v) >= v + 19)
    for vs in cross61.sums(174, 21):
        if len(vs) == 2 and sum(vs) > 153 and not (vs[0] == 21 and vs[1] <= 135):
            continue
        check(sum(six62.price(v, width(v)) for v in vs) + 36 <= 358, vs)
        check(sum(tiers61.raw(v, width(v)) for v in vs) + 72 <= 701, vs)
    print("PASS several at 43")


def verify():
    intervals()
    deleted()
    several()
    low, high = six62.local(62)
    check(tiers61.packed(last=26, n=62, primary=43) == 66)
    check(62 + 27 - 43 - 27 < 21 and 62 + 9 - 43 == 28)
    check(701 + 66 < 2 * high and max(358 + 76, 367 + 67) < low)
    print("PASS largest 43 at 62", low - 434)


if __name__ == "__main__":
    verify()
