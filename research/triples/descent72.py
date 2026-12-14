"""Integer certificates for the conditional descent at 72, 73, 74.
Only the nominal count is split. Charges and demands are in sixteenths.
See threshold-72.md. The geometric price and incidence inputs remain hypotheses.
"""

import argparse
import csv
from fractions import Fraction as F
from functools import cache
from io import StringIO
from math import isqrt
from pathlib import Path

import numpy as np

import curve_bills as cv
import deep_cut_base as cut
import fan_cover as fc
import fan_labels_dense as dense
import path_bills as pb
from fan_bills import require

P = (48, 49, 50, 51, 52, 53, 54, 56, 58, 59, 60, 64, 72)
B = cv.Charges(P)


@cache
def money(n):
    f = n - 4 - pb.delta(n)

    def r(p):
        d, x, e = cv.coefficients(p)
        return F(16 * n * (n - 1) * d - (32 * d + x + 4 * e) * f + 12 * e, d)

    return tuple(map(r, P)) + (F(16 * (n * (n - 1) - 65 * f + 200)),)


@cache
def cost(n, m, H):
    # H counts six times the nominal triples. All exact triples are nominal.
    if m < 22 or H < 0:
        return (0,) * (len(P) + 1)
    h = min(m, (n + 3) // 2, (3 + isqrt(9 + 4 * H)) // 2)
    main = B.nonpair(m, max(12, h))[min(H, pb.base.ordinary(m)) // 6]
    N = m // 2
    k = n - m
    if m % 2 == 0 and (N - k) * (k - 1) <= n - 4 - pb.delta(n) and 3 * N * (N - 1) <= H:
        if m <= (n + 3) // 2 and 3 * N * (N - 1) + N * (N - 3) <= H:
            main = np.maximum(main, B.pair(N) + B.circle(N))
        elif pb.feasible(n, N):
            main = np.maximum(main, B.pair(N))
    if m <= 25:
        D = (0, 6, 18, 30)[m - 22]
        return tuple(
            min(int(t), max(0, 16 * D - 32 * (p - 48))) for p, t in zip(P, main)
        ) + (16 * (3, 10, 21, 30)[m - 22],)
    return tuple(map(int, main)) + (int(main[0]) + 96,)


def extra(n, m, a):
    return max(
        3 * i * (a - i) + i * (i - 1) - (n - m - a + i) * max(0, n - 2 * m - 1)
        for i in range(max(0, m + a - n), 10)
    )


def test(n, m, low, h, quote=cost):
    # With m=0 there is no removal and h is the largest allowed size.
    # Otherwise [low,h] counts unordered nominal triples of the removed row.
    K = n * n - 3 * m * (n - m) - 4 - pb.delta(n)
    need = [x - y for x, y in zip(money(n), quote(n, m, 6 * h))]
    data = [
        (a, quote(n, a, min(pb.base.ordinary(a), K + extra(n, m, a) - 6 * low)))
        for a in range(22, min(m, n - m + 9) + 1)
    ]
    if m == 0:
        data = [(a, quote(n, a, pb.base.ordinary(a))) for a in range(22, h + 1)]
    end = fc.endpoint(n, m)
    start = 0
    blocks = []
    while start < end:
        best = start
        for j, r in enumerate(need):
            if r <= 0:
                continue

            def ok(e):
                return all(
                    fc.success(
                        n, m, start, e, a, y[j] * r.denominator, r.numerator, 1000
                    )
                    for a, y in data
                    if y[j]
                )

            if not ok(best + 1):
                continue
            x, y = best + 1, end + 1
            while y - x > 1:
                t = (x + y) // 2
                if ok(t):
                    x = t
                else:
                    y = t
            best = x
            choice = (P + ("flex",))[j]
            if best == end:
                break
        if best == start:
            return None
        blocks.append((start, best, choice))
        start = best
    return blocks


def rec(n, m, low, h, quote=cost):
    r = test(n, m, low, h, quote)
    if r:
        return [(low, h, r)]
    if low == h:
        return []
    t = (low + h) // 2
    a = rec(n, m, low, t, quote)
    if not a:
        return []
    b = rec(n, m, t + 1, h, quote)
    return a + b if b else []


ROOT = Path(__file__).resolve().parent
# Last unremoved size, last scalar size, last size before the angular region.
BANDS = {72: (40, 52, 56), 73: (37, 50, 58), 74: (40, 52, 58)}


def scalar():
    yield ("n", "first", "last", "nominal_min", "nominal_max", "left", "right", "price")
    for n, (first, last, _) in BANDS.items():
        for row in test(n, 0, 0, first):
            yield (n, 0, first, 0, 0, *row)
        for m in range(first + 1, last + 1):
            parts = rec(n, m, 0, pb.allowance(n, m) // 6)
            require(parts, n, m)
            for low, high, blocks in parts:
                for row in blocks:
                    yield (n, m, m, low, high, *row)


def phi(d, t):
    q, r = divmod(t, d)
    return q * (t + r - d)


def packing(n, m):
    """Ordered pair count, balanced separately inside and outside the primary."""
    k = n - m

    def fee(a):
        x = cost(n, a, pb.base.ordinary(a))[-1]
        require(x % 16 == 0)
        return x // 16

    best = max(fee(a) for a in range(22, k + 10))
    if k < 17:
        return best
    require(13 * m >= 9 * k)
    states = {0: 0}
    for q in range(1, 101):
        nxt = {}
        for a in range(22, k + 6):
            for z, paid in states.items():
                y = z + a - 9
                if phi(m, 9 * q) + phi(k, y) <= 9 * q * (q - 1):
                    nxt[y] = max(nxt.get(y, 0), paid + fee(a))
        if not nxt:
            return best
        if q >= 2:
            best = max(best, max(nxt.values()))
        states = nxt
    raise ArithmeticError(("packing did not terminate", n, m))


def middle():
    yield (
        "n",
        "m",
        "k",
        "w",
        "M",
        "H",
        "s",
        "A",
        "S",
        "piece",
        "primary",
        "secondary",
        "demand",
        "gap",
    )
    for n, (_, last, end) in BANDS.items():
        for m in range(last + 1, end + 1):
            k = n - m
            save = cut.propose(n, m, k)[3:] if 3 * k <= m else (0, 0, 0, 0)
            U = pb.allowance(n, m, save[0])
            if m >= 54:
                first, table = dense.TABLE[n]
                A, S, limit = table[m - first]
                val = pb.charges(n, m, U // 6, A, S, limit)
            else:
                A = S = limit = 0
                val = int(pb.amount(n, m, U)[0])
            require(val % 16 == 0)
            primary = val // 16 + 6
            other = packing(n, m)
            H = money(n)[-1] / 16
            require(H.denominator == 1 and H > primary + other, n, m, primary, other, H)
            yield (
                n,
                m,
                k,
                *save,
                A,
                S,
                limit,
                primary,
                other,
                int(H),
                int(H) - primary - other,
            )


def main(write):
    for name, rows in [("scalar", list(scalar())), ("middle", list(middle()))]:
        target = ROOT / ("descent72_" + name + ".csv")
        buf = StringIO()
        csv.writer(buf, lineterminator="\n").writerows(rows)
        raw = buf.getvalue()
        if write:
            target.write_text(raw, encoding="ascii", newline="\n")
        require(target.read_text(encoding="ascii") == raw, name)
        if name == "middle":
            cut.audit_rows([row[:7] for row in rows[1:]])
        print("PASS", name, len(rows) - 1, "rows")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true")
    main(cli.parse_args().write)
