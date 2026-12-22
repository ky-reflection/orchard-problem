"""Three more populations at 61 after the cold-corner comparison."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt

import audit_pivots62
import centres62 as c
import deletion64
import exclusive68 as ex
import hinge61
import narrow62
import packs62
import pair_profile
import pivots62
from audit_120 import check

ROWS = (33, 34, 35)
HALF = {31: 171, 33: 228, 34: 267, 35: 306}


def sums(bound, low, total=()):
    for i in range(total[-1] if total else low, bound + 1):
        if total:
            yield total + (i,)
        yield from sums(bound - i, low, total + (i,))


def three():
    for m, target in HALF.items():
        check(c.audit72.K(61, m) <= c.audit72.K(62, m))
        peak = 0
        for kind, key, cells in c.boxes.domains(m):
            if kind in ("pair", "circle") or len(cells) < 30:
                continue
            peak = max(peak, len(cells))
            for mask, j in c.choices(cells, target, 6):
                pivots62.check_box(m, kind, key, cells, mask, j, cap=target)
        check(max(c.COST[30]) <= target)
        check(all(c.boxes.expansion(v) >= v + 22 for v in range(30, 165)))
        if m == 34:
            check(ex.oval68.pair(61, m)[10] + 288 <= 8 * target)
        if m >= 33:
            check(max(c.COST[31]) <= target)
        limit = {31: 80, 33: 94, 34: 103, 35: 111}[m]
        c.dense.verify(61, m, 200, limit, 500, m, c.middle60.chords)
        U = min(c.audit72.K(61, m), c.audit72.path.pure(m)) // 6
        other = max(peak, {31: 77, 33: 92, 34: 100, 35: 100}[m])
        check(U - 66 <= limit and other <= limit)
        for sizes in sums(limit, 30):
            if len(sizes) == 2 and sum(sizes) > other and sum(map(c.boxes.expansion, sizes)) > U:
                continue
            check(sum(map(c.grid, sizes)) + 36 <= target, m, sizes)
        print("PASS pivot and multiple pieces", m, target)
    for sizes in sums(100, 30):
        if sum(sizes) > 94:
            check(sum(map(c.grid, sizes)) + 18 <= 240)
    audit_pivots62.shapes(tuple(HALF.items()))


def secondary(m, top, light=False):
    fees = dict(c.COST)
    fees[31] = HALF[31], 0 if m == 35 else 204
    fees[32] = 207, 0
    fees[33] = HALF[33], 0
    check(9 * 61 <= 24 * m)

    @cache
    def go(q, total, last, flag, heavy, big):
        if q == 20:
            return 0
        best = 0
        for a in range(24, last + 1):
            for i, amount in enumerate(fees[a]):
                if not amount or (i and (light or (a == last and not flag))):
                    continue
                b = heavy + int(i and a != 30)
                g = big + int(i and a >= 30)
                w = q + 1
                load = packs62.load(m, 9 * w) + packs62.load(61 - m, total + a - 9 * w)
                if g <= 1 and load + comb(b, 2) <= 9 * comb(w, 2):
                    best = max(best, amount + go(w, total + a, a, i, b, g))
        return best
    return F(go(0, 0, top, 1, 0, 0), 2)


def deletion_models(m):
    for kind, key, cells in c.boxes.domains(m):
        if kind == "rank" and 2 * key <= 3 * (m - 1):
            yield cells, deletion64.ranks(m, key)
        if kind == "split":
            x, n, parity = key
            yield cells, deletion64.split(n, x, parity)
    for x in range(6, m - 3):
        for t in range(m + x):
            cells = pair_profile.sites(x, m - x, 1, t)
            if len(cells) >= 60:
                yield cells, tuple((a, b, x + t - a - b) for a, b in combinations(range(x), 2)
                                   if 0 <= t - a - b < m - x)
    for x in range(4, m // 3 + 1):
        for y in range(x, (m - x) // 2 + 1):
            z = m - x - y
            for t in range(m):
                cells = [(a, b, t - a - b) for a in range(1, x - 1)
                         for b in range(1, y - 1) if 1 <= t - a - b < z - 1]
                if len(cells) >= 60:
                    yield cells, tuple((a, x + b, x + y + t - a - b)
                                       for a in range(x) for b in range(y)
                                       if 0 <= t - a - b < z)


def closed():
    check(max(c.grid(v) + 36 for v in range(30, 60)) < 238)
    for kind, key, cells in c.boxes.domains(35):
        if kind in ("repeat", "separate") and len(cells) >= 60:
            check(not any(c.choices(cells, 237, 6)))
    for a, cost, tail in ((32, 237, 0), (31, 275, 9)):
        internal = min(sum((i + j + k - t) % a == 0 for i, j, k in combinations(range(a), 3))
                       for t in range(3))
        check(591 - internal - (a * (61 - a) - 57 + 1) // 2 <= tail)
        for m in (34, 35):
            U = max((c.audit72.K(61, m) + 3 * k * (a - k) + k * (k - 1)) // 6
                    for k in range(m + a - 61, 10)) - internal
            check(U < 3 * 52)
            for v, w in combinations_with_replacement(range(30, 71), 2):
                if v + w <= 98 or c.boxes.expansion(v) + c.boxes.expansion(w) <= U:
                    check(c.grid(v) + c.grid(w) + 36 <= cost)
        for m in (33, 34, 35):
            for cells, triples in deletion_models(m):
                if len(cells) < 60 or not any(c.choices(cells, cost, 6)):
                    continue
                check(deletion64.surviving(m, triples) > tail)
        print("PASS exterior triples at circle", a, tail)


class SmallSplit(pair_profile.Profile):
    def split(self, n, x, v, w):
        check(min(v, w) < 21, n, x, v, w)

    def paths(self, *args):
        check(False, args)


def raw(v, j):
    return 5 * (6 * v - 12 * j + 66)


def four():
    # At 21 sites a positive contribution needs at least 17 chains.
    for a in range(2, 6):
        for b in range(a, (16 - a) // 2 + 1):
            for t in range(8):
                pts = [(i, j, t - i - j) for i in range(a) for j in range(b)
                       if 0 <= t - i - j < 16 - a - b]
                check(len(pts) <= 21)
                if len(pts) == 21:
                    check(c.boxes.degrees(set(pts))[5] == 0)
    check(ex.side_boxes.bound(32)[0] // 16 + 24 <= 186)
    check(ex.oval68.pair(61, 34)[4] // 16 + 24 <= 186)
    for m, cap, S in ((34, 186, 100), (35, 199, 106)):
        U = c.audit72.K(61, m) // 6
        prof = SmallSplit(61, m, c.audit72.labels.capacities(m, 32), U, 500, 0)
        c.dense.verify(61, m, 300, S, 500, m, c.middle60.chords, profile=prof)
        check(U - 3 * 19 <= 107)
        check(all(c.boxes.expansion(v) >= v + 19 for v in range(21, U + 1)))
        check(all(6 * v - 12 * (j - 9) - 42 <= 150
                  for v in range(60, 99) for j in range(10, 3 * v + 1)
                  if 12 * v - 27 * (j - 9) - 84 + 36 <= 120))
        bound = {v: raw(v, isqrt(12 * v - 4) + 1) // 5 for v in range(21, 101)}
        bound[21] = -12
        tight = {v: 0 for v in range(78, 86)}
        for kind, key, cells in c.boxes.domains(m):
            if kind in ("circle", "pair") or len(cells) < 60:
                continue
            check(len(cells) <= 98)
            for mask, j in c.choices(cells, 120, 6):
                v = mask.bit_count()
                if raw(v, j) + 120 > 5 * cap:
                    box = [p for i, p in enumerate(cells) if mask >> i & 1]
                    narrow62.test_box(box, j, 5 * cap, model=(kind, key), m=m, price=raw)
                for w in tight:
                    if w <= v:
                        tight[w] = max(tight[w], raw(w, j) // 5)
        for w in tight:
            bound[w] = min(bound[w], max(150, tight[w]))
        check(max(bound[v] for v in range(21, 60)) + 24 <= cap)
        for sizes in sums(max(S, U - 57), 21):
            if len(sizes) == 2 and sum(sizes) > S:
                continue
            check(sum(bound[v] for v in sizes) + 24 <= cap, m, sizes)
        print("PASS price four", m, cap)


def verify():
    need = hinge61.local()
    three()
    closed()
    four()
    for m, a, first, light in ((33, 33, 114, False), (32, 33, 120, True),
                                (34, 32, F(267, 2), False), (35, 31, 153, False)):
        rest = secondary(m, a, light)
        check(first + rest < need[61, 6], m, first, rest)
        print("PASS secondary prices", m, first, rest)
    check(F(237, 2) + 120 < need[61, 6] and F(275, 2) + 102 < need[61, 6])
    for m, a in ((34, 33), (35, 32), (35, 33)):
        r = 3 if m + a == 67 else 8
        cost = ex.bound(61, m, a) + 6 * r
        check(cost < need[61, r], m, a, cost)
        print("PASS joint prices", m, a, cost)
    check(all(p <= 162 or d >= 288 for _, d, p in ex.offers(61, 35)))
    check(2 * (288 + 288) > 2 * 26 * 34 + 57 - 26 ** 2)
    check(199 + 186 < need[61, 8])
    print("PASS last pairs at 61 through 35", need[61, 8] - 385)


if __name__ == "__main__":
    verify()
