"""Independent rational replay of the two descent72 tables. No NumPy or generator."""

import csv
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement
from math import isqrt
from pathlib import Path

import audit_curve as curve
import audit_fan_bills as labels
import audit_path as path
import audit_segment
import fan_labels_dense_audit as dense
from audit_120 import check

ROOT = Path(__file__).resolve().parent
# First removed size, first middle size, first angular size
BANDS = {72: (41, 53, 57), 73: (38, 51, 59), 74: (41, 53, 59)}


def defect(n):
    return n - 4 - 2 * (n % 3 == 0)


def K(n, m):
    return n * (n - 1) + defect(n) - 3 * m * (n - m)


def small_fees():
    for m, cap, one, two in zip(
        range(22, 26), (35, 40, 46, 51), (0, 6, 18, 24), (0, 6, 18, 30)
    ):
        # One positive piece needs at least 24 sites and 17 chains.
        options = []
        for v in range(8, cap + 1):
            j = isqrt(12 * v - 4) + 1
            price = min(one, 6 * v - 12 * j + 66)
            if price > 0:
                check(v >= 24 and j >= 17)
                options.append((v, j, price))
        for (x, j, v), (y, k, w) in combinations_with_replacement(options, 2):
            if x + y <= cap or x + y + j + k + 6 <= m * (m - 1) // 6:
                check(v + w <= two)
        check(
            3 * 24 > cap
            and 48 + 24 + 24 + 17 + 6 > m * (m - 1) // 6
            and 3 * 44 > m * (m - 1) // 6
        )


def funds(n, p):
    if p == "flex":
        return 16 * (n * (n - 1) - 65 * defect(n) + 200)
    x, e = curve.prices()[int(p)]
    return 16 * (n * (n - 1) - 2 * defect(n) - x * defect(n) - 4 * e * (defect(n) - 3))


@cache
def price(n, m, nom, p):
    if m <= 21 or nom < 0:
        return 0
    if p == "flex":
        if m <= 25:
            return 16 * (3, 10, 21, 30)[m - 22]
        return price(n, m, nom, "48") + 96
    P = int(p)
    check(P >= 48)
    idx = labels.PRICES.index(P)
    h = max(
        [12] + [a for a in range(12, min(m, path.circle(n)) + 1) if a * (a - 3) <= nom]
    )
    full = path.pure(m) // 6
    v = curve.amounts(labels.capacities(m, h), full, min(nom // 6, full))[idx]
    N = m // 2
    k = n - m
    if m % 2 == 0 and (N - k) * (k - 1) <= defect(n) and nom >= 3 * N * (N - 1):
        pair = curve.amounts(labels.strip(N), N * (N - 5) // 2, -1)[idx]
        if m <= path.circle(n) and nom >= 3 * N * (N - 1) + N * (N - 3):
            t = labels.capacities(N, N, True) if N >= 12 else None
            v = max(v, pair + (curve.amounts(t, t[-1], -1)[idx] if t else 0))
        elif (
            N * (N + 1) // 2 + 2 * N * k - k * (k - 1) - defect(n)
            <= k * (N + 8) + 2 * N
        ):
            v = max(v, pair)
    if m <= 25:
        v = min(v, max(0, 16 * (0, 6, 18, 30)[m - 22] - 32 * (P - 48)))
    return v


def weights():
    # Number of ordered label triples supported on a line is accounted for in sixes.
    for xy in ((3, 0, 3, 0, 3, 3, 3, 5, 0, 3), (3, 0, 3, 1, 3, 3, 2, 5, 1, 1)):
        fees = dict(zip(combinations_with_replacement("xyzt", 2), xy, strict=True))
        for a, b, c in combinations_with_replacement("xyzt", 3):
            pay = fees[a, b] + fees[a, c] + fees[b, c]
            check(
                pay
                >= 3
                + 6 * (set((a, b, c)) <= set("xz"))
                + 6 * (set((a, b, c)) <= set("yz"))
            )


def scalar(filename="descent72_scalar.csv", bands=BANDS, quote=price):
    groups = defaultdict(list)
    with (ROOT / filename).open(encoding="ascii") as f:
        for row in list(csv.reader(f))[1:]:
            n, m, z, u, v, left, right = map(int, row[:-1])
            groups[n, m, z, u, v].append((F(left, 1000), F(right, 1000), row[-1]))
    expected = set()
    checks = 0
    for n, (first, mid, _) in bands.items():
        for m in [0, *range(first, mid)]:
            z = m or first - 1
            start = 0
            for key in sorted(k for k in groups if k[:3] == (n, m, z)):
                expected.add(key)
                u, v = key[3:]
                check(start == u <= v)
                start = v + 1
                center = 9 if m else 0
                scale = F(m, 9 * (m - 9)) if m else F(1, 9)
                check(not m or m * m > 9 * n)
                prev = 0
                for left, right, p in groups[key]:
                    check(left == prev < right)
                    prev = right
                    room = funds(n, p) - quote(n, m, 6 * v, p)
                    check(room > 0, key, p)
                    for a in range(22, min(z, n - m + 9) + 1):
                        nominal = path.pure(a)
                        if m:
                            nominal = min(
                                nominal,
                                max(
                                    K(n, m)
                                    + 3 * i * (a - i)
                                    + i * (i - 1)
                                    - 6 * u
                                    - (n - m - a + i) * max(0, n - 2 * m - 1)
                                    for i in range(10)
                                    if m + a - i <= n
                                ),
                            )
                        c = quote(n, a, nominal, p)
                        if not c:
                            continue
                        check(right < a)
                        b = c * (a - 9)
                        vertex = (room * a + b * scale * center) / (room + b * scale)
                        for x in (left, right, max(left, min(right, vertex))):
                            check(
                                room * (a - x) ** 2
                                > b * (n - m - scale * (x - center) ** 2),
                                key,
                                p,
                                a,
                                x,
                            )
                        checks += 1
                check(prev > center and scale * (prev - center) ** 2 > n - m, key)
            check(
                start == 1 + (min(path.pure(m), K(n, m)) // 6 if m else 0), n, m, start
            )
    check(expected == set(groups))
    print(
        "PASS scalar",
        len(expected),
        "nominal intervals,",
        sum(map(len, groups.values())),
        "slices,",
        checks,
        "quadratics",
    )


def packing(n, m):
    # For each number of secondaries, find the largest possible total
    # excess. Bound profit by a single affine majorant with optimal slope.
    k = n - m
    val = {a: price(n, a, path.pure(a), "flex") // 16 for a in range(22, k + 10)}
    best = max(val.values())
    if k < 17:
        return best

    def pairs(x, t):
        return sum((j // x) for j in range(t))

    check(13 * m >= 9 * k)
    slopes = {F(0)}
    for a in range(22, k + 6):
        for b in range(22, a):
            slopes.add(F(val[a] - val[b], a - b))
    lines = [
        (p, max(val[a] - p * (a - 22) for a in range(22, k + 6)))
        for p in slopes
        if p >= 0
    ]
    for q in range(2, 101):
        z = 0
        while pairs(m, 9 * q) + pairs(k, 13 * q + z) <= 9 * q * (q - 1) // 2:
            z += 1
        if z == 0:
            return best
        best = max(best, int(min(p * (z - 1) + q * b for p, b in lines)))
    raise ArithmeticError("no packing cutoff")


def middle():
    stats = Counter()
    gaps = []
    with (ROOT / "descent72_middle.csv").open(encoding="ascii") as f:
        data = [tuple(map(int, row)) for row in list(csv.reader(f))[1:]]
    check(
        [(n, m) for n, m, *_ in data]
        == [(n, m) for n, (_, a, b) in BANDS.items() for m in range(a, b)]
    )
    for n, m, k, w, M, H, s, A, S, limit, main, other, total, gap in data:
        check(k == n - m and (w == 0 or m >= 3 * k))
        L = path.budget(n, m, w) // 6
        if m >= 54:
            audit_segment.verify(n, m, 54, stats)
            first, rows = dense.TABLE[n]
            check((A, S, limit) == rows[m - first])
            one = labels.capacities(m, path.circle(n))
            check(not any(path.full(n, m)))
            charged = path.class_costs(one, L, A, S, limit)
        else:
            check((A, S, limit) == (0, 0, 0))
            charged = path.bound(n, m, L)[4]
        check(16 * main == charged + 96, n, m, main, charged)
        sec = packing(n, m)
        check(sec <= other, n, m, sec, other)
        check(total * 16 == funds(n, "flex") and total - main - other == gap > 0)
        gaps.append((gap, n, m))
    print("PASS middle", len(data), "rows, minimum", min(gaps), "segments", dict(stats))


if __name__ == "__main__":
    weights()
    small_fees()
    scalar()
    middle()
