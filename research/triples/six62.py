"""Use six per mark at 41. See six62.md."""

from fractions import Fraction as F
from math import comb
from pathlib import Path

import audit_narrow62
import centres62
import cross61
import exclusive68 as ex
import narrow62
import outer64
import population67
import rays65
import rates61
import slope61
import turn61
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = ((52, 12), (54, 12))


def local(n):
    den, table = rays65.side.read(TABLE, COLUMNS)
    check(not any(table["+support"]))
    for name, row, c, s in turn61.rows():
        terms = [(v, table[k]) for k, v in row.items() if v]
        for i, (p, _) in enumerate(COLUMNS):
            check(
                16 * sum(v * t[i] for v, t in terms) >= den[i] * (c + (p - 48) * s),
                name,
            )
    return [
        population67.demand(n, *(F(table[k][i], den[i]) for k in ("X", "E")))
        for i in range(2)
    ]


def price(v, j):
    return 6 * v - 13 * (j - 9) - 42


def small():
    for j in range(10, 18):
        for a in range(2, j // 3 + 1):
            for b in range(a, (j - a) // 2 + 1):
                for t in range((j - 3) // 2 + 1):
                    pts = [
                        (x, y, t - x - y)
                        for x in range(a)
                        for y in range(b)
                        if 0 <= t - x - y < j - a - b
                    ]
                    narrow62.test_box(pts, j, 0, low=8, high=21, price=price, unit=6)
    check(price(20, 18) + 36 <= 0)
    for m in range(12, 23):
        for kind, t, pts in centres62.boxes.domains(m, pairs=False):
            if kind == "circle" and t[0] == 22:
                continue
            check(len(pts) < 42)
            for box, j in outer64.corners(pts, 21):
                if m <= 20:
                    narrow62.test_box(list(box), j, 0, low=21, price=price, unit=6)
                else:
                    narrow62.test_box(
                        list(box),
                        j,
                        3 if m == 21 else 43,
                        low=21,
                        price=slope61.value,
                        unit=80,
                    )
    for n in (10, 11):
        total = n * (n - 5) // 2
        last = 20 if n == 10 else 23
        check(last < 4 * n and price(total, last + 1) + 36 <= 0)
        cells = [
            (q, q + d, -2 * q - d)
            for q in range((last - 1) // 2)
            for d in range(3, n - 2)
        ]
        for box, j in outer64.corners(cells, 21):
            v = min(len(box), total)
            check(price(v, j) + 36 <= 0 and slope61.value(v, j) + 480 <= 0)
    print("PASS short pieces at six, and fractional bounds through 22")


def pieces():
    for m, peak, S, U, threshold in (
        (29, 64, 66, 116, 80),
        (30, 66, 76, 116, 105),
        (41, 145, 165, 209, 590),
    ):
        cap = 346 if m == 41 else 87
        for kind, t, pts in centres62.boxes.domains(m, pairs=False):
            if kind == "circle" or len(pts) < 45:
                continue
            check(len(pts) <= peak)
            for mask, j in centres62.choices(pts, threshold, 6):
                sub = [p for i, p in enumerate(pts) if mask >> i & 1]
                narrow62.test_box(
                    sub, j, cap, model=(kind, t), m=m, price=price, unit=6
                )
                if m == 41:
                    narrow62.test_box(sub, j, 1572, model=(kind, t), m=m)
        for v in range(21, peak + 1):
            for j in range(slope61.grid(v), 3 * v + 1):
                if v < 45 or rates61.price(54, v, j) + 36 <= threshold:
                    check(price(v, j) + 36 <= cap)
                    if m == 41:
                        check(narrow62.raw(v, j) + 120 <= 1572)
        check(all(centres62.boxes.expansion(v) >= v + 19 for v in range(21, U + 1)))
        check(max(peak, U - 57) <= S)
        for vs in cross61.sums(S, 21):
            if (
                len(vs) == 2
                and sum(vs) > peak
                and sum(map(centres62.boxes.expansion, vs)) > U
            ):
                continue
            check(
                sum(price(v, 18 if v == 21 else slope61.grid(v)) for v in vs) + 36
                <= cap
            )
            if m == 41 and min(vs) >= 30:
                check(sum(narrow62.raw(v, slope61.grid(v)) for v in vs) + 120 <= 1572)
        print("PASS six-mark domains", m)
    check(ex.audit.path.full(62, 30)[8] <= 38 * 16)
    check(ex.side_boxes.bound(32)[0] <= 150 * 16)
    check(
        all(
            ex.price(tuple(x), 0) <= 54
            for k, t, x in centres62.boxes.domains(27, pairs=False)
            if k == "circle"
        )
    )
    check(
        all(
            6 * v - 12 * j + 66 > 54 or price(v, j) + 36 <= 87
            for v in range(21, 65)
            for j in range(slope61.grid(v), 3 * v + 1)
        )
    )


def joint(a):
    best = 0
    for k in range(a - 21, 10):
        x, y, z = 41 - k, a - k, 21 - a + k
        E = (40 * x + (a - 1) * y + 58 - (x - z) * y) // 2
        for u, d, p in ex.offers(62, 41):
            for w, e, q in ex.offers(62, a):
                if a >= 29:
                    w = max(w, 117)
                    e = max(e, 3 * w - 126)
                if d + e > E or 6 * (u + w) > ex.audit.K(62, 41) + k * (
                    3 * a - 2 * k - 1
                ):
                    continue
                best = max(best, slope61.fee(p) + slope61.fee(q))
    return F(best, 20)


def verify():
    demand, _ = local(62)
    check(346 + 87 < demand)
    print("PASS six per mark", demand, demand - 433)
    small()
    pieces()
    den, table = rays65.side.read(slope61.TABLE, slope61.COLUMNS)
    low, high = [
        population67.demand(62, *(F(table[k][i], den[i]) for k in ("X", "E")))
        for i in range(2)
    ]
    check(max(p for _, _, p in ex.offers(62, 41)) == 360)
    def loss(t):
        return 2 * t + 42 - rates61.fee(t)

    for u in range(6, 361, 6):
        check(slope61.fee(u - 6) < slope61.fee(u))
        check(all(loss(u) <= loss(t) + loss(u - t) for t in range(6, u, 6)))
    check(audit_narrow62.pack(41, 62, 25) == 102)
    check(F(1572 + 110, 5) < high)
    # A full 26-circle. At most five further rows of size 22.
    check(41 + 26 + 22 - 9 - 9 - 8 > 62)
    check(9 * 7 - 41 + 4 * (18 + 6 * 13) - 10 * 21 > 9 * comb(7, 2))
    check(ex.cap(26, 26, 53, 36, 100) == 36)
    check(
        all(
            ex.price(tuple(x), 0) <= 36
            for k, t, x in centres62.boxes.domains(26, pairs=False)
            if k == "circle"
        )
    )
    check(F(slope61.fee(360) + slope61.fee(36) + 5 * 43 + 29 * 3, 20) < low)
    for a in range(27, 31):
        cost = joint(a) + (F(29 * 3, 20) if a == 27 else 0)
        check(0 < cost < low, a, cost, low)
        print("PASS joint at 41", a, cost, low - cost)


if __name__ == "__main__":
    verify()
