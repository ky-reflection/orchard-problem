"""The largest smooth population 44 at 62. See spares62.md."""

from functools import cache
from itertools import combinations

import centres62 as c
import chords61
import exclusive68 as ex
import fortythree62
import outer64
import six62
import tiers61
import tracks68
import twopath65
from audit_120 import check
from pair_profile import sites


def marks(x, span):
    if 3 * (span + 2) >= 2 * (x - 1):
        return 6
    return 2 + (3 * span > x - 1) + (3 * (span - 2) > x - 1)


def induced(x, cells):
    pivots = []
    edges = 0
    for a, b, h in cells:
        d = sum((a + u, b + v, h + w) in cells for u, v, w in c.boxes.MOVES)
        edges += d
        if d == 5 and b - a == 4:
            pivots.append(h)
    span = max(pivots) - min(pivots) if pivots else 0
    return 3 * len(cells) - edges // 2, min(len(pivots), marks(x, span))


def alone(x, y, t, box, j):
    # A full 27-circle is excluded separately for the only higher sum.
    limit = 363 if (x, t) == (28, 34) else 362
    bound = marks(x, 2 * ((y - 5) // 2))
    for v in range(len(box), 124, -1):
        if six62.price(v, j) + 6 * bound <= limit:
            break
        for omit in combinations(box, len(box) - v):
            chains, retained = induced(x, box.difference(omit))
            if chains < j:
                continue
            check(six62.price(v, chains) + 6 * retained <= limit, x, t, v, chains)
            check(six62.price(v, chains + 1) + 6 * bound <= limit)


@cache
def other(x, t):
    y = 44 - x
    records = {keys for _, _, _, keys, _ in twopath65.survivors(62, 44, x, y, t)}
    for keys in records:
        for p, i in keys:
            if (p, i) != (1, t):
                check(len(sites(x, y, p, i)) < 21, x, t, p, i)
        if (x, t) == (28, 34):
            rows = [r for key in keys for r in twopath65.triples(x, y)[key]]
            chords61.survive(44, rows, 60)
    return len(records)


def pairs(v, j, cutoff):
    for w in range(21, cutoff - 124):
        u = min(v, cutoff - w)
        if u < 125:
            continue
        if six62.price(u, j) + six62.price(w, tiers61.width(w)) + 36 > 362:
            return False
    return True


def repeated():
    for x in range(8, 41):
        y = 44 - x
        for t in range((x + 41) // 2 + 1):
            domain = sites(x, y, 1, t)
            check(len(domain) <= 141)
            for box, j in outer64.corners(domain, 125):
                alone(x, y, t, box, j)
                if not pairs(len(box), j, 156):
                    other(x, t)
    print("PASS repeated paths at 44", other(28, 34), other.cache_info())


@cache
def grid(n, k):
    if k == 0:
        return 0
    return max(
        six62.price(v, tiers61.width(v)) + grid(n - v, k - 1)
        for v in range(21, n - 21 * (k - 1) + 1)
    )


def several():
    ex.dense.verify(
        62, 44, 153, 156, 500, 42, ex.middle60.chords, max_split=42, grid=True
    )
    check(ex.audit.K(62, 44) // 6 == 244)
    expand = c.boxes.expansion
    for n in range(42, 245):
        check(all(expand(n) <= expand(i) + expand(n - i) for i in range(21, n - 20)))
    for a in range(21, 124):
        for b in range(21, 145 - a):
            check(expand(a) + expand(b) + expand(165 - a - b) > 244)
    for k in range(3, 165 // 21 + 1):
        check(grid(164, k) + 36 <= 362)
    check(grid(141, 2) + 36 <= 362)
    for v in range(21, 154):
        j = tiers61.width(v)
        if v <= 124:
            check(six62.price(v, j) + 36 <= 350)
        for w in range(21, min(v, 156 - v) + 1):
            if j + tiers61.width(w) < 43:
                check(tiers61.raw(v, j) + tiers61.raw(w, tiers61.width(w)) + 72 <= 701)
            check(
                six62.price(v, fortythree62.width(v))
                + six62.price(w, tiers61.width(w))
                + 36
                <= 362
            )
    print("PASS multiple pieces at 44")


def verify():
    check(not any(ex.audit.path.full(62, 44)))
    for N in range(21, 26):
        check(not tracks68.closed(44, 42, N, 62))
    for x in range(2, 35):
        for y in range(2, 37 - x):
            z = 38 - x - y
            for t in range(39):
                check(
                    sum(0 <= t - i - j < z for i in range(x) for j in range(y)) <= 121
                )
    for kind, _, pts in c.boxes.domains(44, pairs=False):
        if kind in ("repeat", "separate"):
            for box, j in outer64.corners(pts, 125):
                check(j >= fortythree62.width(len(box)))
                check(six62.price(len(box), j) + 36 <= 350)
    repeated()
    several()
    check(62 + 9 - 44 == 27 and 62 + 27 - 44 - 27 < 21)
    check(tiers61.packed(last=26, n=62, primary=44) == 66)
    ex.dense.verify(62, 27, 200, 55, 500, 27, ex.middle60.chords)
    check(tiers61.SMALL[27][0] == 75)
    for kind, key, pts in c.boxes.domains(27, pairs=False):
        if kind == "circle" and key[0] == 27:
            for box, j in outer64.corners(pts, 36):
                check(six62.price(len(box), j) <= 36)
    check(grid(64, 2) + 36 <= 72 and grid(64, 3) + 36 <= 72)
    check(max(six62.price(v, tiers61.width(v)) for v in range(21, 36)) <= 36)
    check(2 * (611 - 60 - 108) + 58 < 27 * 35)
    # Switching prices, a loss below 25 is already harmless by size.
    for v in range(21, 154):
        for j in range(tiers61.width(v), 34):
            check(tiers61.raw(v, j) + 72 <= 701)
    low, high = six62.local(62)
    check(362 + 72 < low and 701 + 75 < 2 * high)
    print("PASS largest 44 at 62", low - 434, high - 388)


if __name__ == "__main__":
    verify()
