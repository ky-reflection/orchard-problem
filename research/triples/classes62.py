"""Several positive pieces on 46 to 49 originals. See finish62.md."""

from functools import cache

import exclusive68 as ex
import outer64
import slope62 as s
import triplet60
import twopath65
from audit_120 import check
from pair_profile import sites
from polyfan_flex_boxes import expansion

# Marked primary in sixteenths, two-class cutoff.
ROWS = {46: (6538, 161), 47: (6634, 162), 48: (6806, 161), 49: (6972, 168)}


@cache
def pay(v):
    """Unmarked amount of a class with exactly v sites in positive pieces."""
    if not v:
        return 0
    return max((s.grid(i) + pay(v - i) for i in range(21, v + 1)), default=-100000)


@cache
def best(last, room):
    if last < 21 or room < expansion(21):
        return 0
    value = best(last - 1, room)
    if expansion(last) <= room:
        value = max(value, pay(last) + best(last, room - expansion(last)))
    return value


@cache
def ceiling(domain, low):
    n = len(domain)
    check(n >= low >= 21)
    return max(
        [s.grid(i) for i in range(21, low)]
        + [s.price(len(box), j) for box, j in outer64.corners(domain, low)]
        + [s.best(n, k) for k in range(2, n // 21 + 1)]
    )


class Prices:
    def __init__(self, m):
        self.m = m
        cap, self.cutoff = ROWS[m]
        self.target = cap - 576
        self.room = ex.audit.K(62, m) // 6
        self.tests = 0

    def path_prices(self, length, omit):
        # Single pieces checked separately in finish62.
        check(length == 42 and not omit)

    @cache
    def score(self, v, w, unused=None, *, limit=100000):
        # The dense verifier uses 650 as a dummy price for the old slope.
        if unused is not None:
            check(unused == 650)
        return max(
            min(limit, pay(i)) + best(min(i, w), self.room - expansion(i))
            for i in range(21, min(160, v) + 1)
        )

    def split(self, N, x, v, w):
        if min(v, w) < 21:
            return
        check(self.score(w, v) <= self.target)
        if self.score(v, w) <= self.target:
            return
        for e in (0, 1):
            domain = tuple(
                (i, h, -i - h)
                for i in range(1, x - 1)
                for d in range(3, N - 2)
                if (i + d) % 2 == e
                for h in [(e - i - d) // 2]
            )
            check(
                len(domain) <= v
                and self.score(v, w, limit=ceiling(domain, 115)) <= self.target
            )

    def paths(self, x, y, a, i, b, j, v, w):
        if min(v, w) < 21:
            return
        if w > v:
            a, i, b, j, v, w = b, j, a, i, w, v
        if max(self.score(v, w), self.score(w, v)) <= self.target:
            return
        self.tests += 1
        left, right = sites(x, y, a, i), sites(x, y, b, j)
        check(len(left) == v and len(right) == w)
        high = ceiling(left, min(126, max(21, v - 8)))
        if (
            self.score(w, v) <= self.target
            and self.score(v, w, limit=high) <= self.target
        ):
            return
        low = ceiling(right, max(21, w - 6))
        if self.fits(v, w, high, low, 160):
            return
        check(1 in (a, b))
        t, other = (i, (b, j)) if a == 1 else (j, (a, i))
        for row in twopath65.survivors(
            62, self.m, x, y, t, other if other[0] != 1 else None
        ):
            keys = row[3]
            if other not in keys:
                continue
            check(self.m - x - y < 4)
            tail = max(
                [0]
                + [
                    len(sites(x, y, p, z))
                    for p, z in keys
                    if (p, z) not in ((a, i), (b, j))
                ]
            )
            if self.fits(v, w, high, low, tail):
                continue
            # The smaller domain has no positive marked piece at all.
            check(w <= 30)
            for box, J in outer64.corners(right, 21):
                s.narrow62.test_box(list(box), J, 0, low=21, price=s.price, unit=96)

    @cache
    def fits(self, v, w, high, low, tail):
        for i in range(21, min(v, 160) + 1):
            for j in range(21, min(w, 160) + 1):
                room = self.room - expansion(i) - expansion(j)
                if room < 0:
                    break
                value = (
                    min(pay(i), high) + min(pay(j), low) + best(min(i, j, tail), room)
                )
                if value > self.target:
                    return False
        return True

    def several(self):
        check(max(s.best(160, k) for k in range(2, 8)) <= self.target)
        count = 0
        for v in range(21, 161):
            for w in range(21, min(v, self.cutoff - v) + 1):
                room = self.room - expansion(v) - expansion(w)
                if room < 0:
                    continue
                top = pay(v) + pay(w)
                if top + best(w, room) <= self.target:
                    continue
                check(self.m == 49 and v + w >= 156)
                check(top + best(min(w, max(43, 211 - v - w)), room) <= self.target)
                count += 1
        if count:
            triplet60.circles(62, 49, 212)
            triplet60.paths(62, 49, 156, 212, 350)
        ex.dense.verify(
            62,
            self.m,
            160,
            self.cutoff,
            650,
            42,
            ex.middle60.chords,
            profile=self,
            max_split=42,
            grid=True,
            aab_cap=160,
            abc_limit=154,
        )
        print("PASS several", self.m, self.room, count, self.tests, flush=True)


def verify():
    for m in ROWS:
        Prices(m).several()


if __name__ == "__main__":
    verify()
