"""Independent rational replay of orchard_fibre.lean.

Parameterise the last two counts by the number of unused vertices.
Check the spectral estimate at every integer B, including both parities.
The geometric implications are explained in fibres-80.md and fibres-75.md.
"""

from collections import Counter
from fractions import Fraction as F
from math import ceil

from audit_curve import maximum, check


def verify(n, m, counts, parameters=None):
    counts["sizes"] += 1
    k = n - m
    c = k + 1
    f = n - 4 - 2 * (n % 3 == 0)
    ep = (n - 1) % 2
    G = 2 * f - ep * k
    D = m + k * (m - m % 2) + G
    R = F(104 if m == 63 else 109, 3)
    M, H = 2 * c + 6, m - 6
    a = m - M
    b = max(i for i in range(m) if 2 * i < H and 2 * i * i < R**2)
    if n < 80:
        r, b = {
            (76, 60): (97, 24),
            (77, 62): (109, 27),
            (79, 64): (109, 25),
        }.get((n, m), (104, 24))
        R = F(r, 3)
    if parameters is not None:
        r, b = parameters
        R = F(r, 3)
        check(60 <= n <= 71 and k >= 3 and m - 1 >= 48)
    else:
        check(m - 1 >= 59)
    matching = parameters is not None and (n, m) in ((64, 51), (68, 54))
    sharp = parameters is not None and (n, m) in ((61, 50), (69, 56), (71, 57))
    if sharp:
        check(ep == 0)
        if n != 71:
            M, H = 2 * c + 5, m - 5
            a = m - M
    d = b + 1 - c

    def parity(x):
        return ep + 2 * ceil(F(x - ep, 2))

    check(k >= 1 and 0 < R < m - 1 and c <= b and 2 * b < H)
    check(a > 2 and M < H <= m)
    if 2 * b**2 >= R**2:
        counts["extended arcs"] += 1
        v = c + ep
        check(b < R)
        # All splits of the excess budget on a representative pair.
        for i in range(0, 2 * (G - ep * m) // a + 1, 2):
            for j in range(0, 2 * (G - ep * m) // a - i + 1, 2):
                x, y = v + i, v + j
                check(x * x + y * y < R**2)
                check((2 * b * b + x * y - R**2) ** 2 < (R**2 - x * x) * (R**2 - y * y))
    for x in range(m + 1):
        if (x - 2 * c) * (m - x) <= G:
            check(x <= M or x >= H, n, m, x)
    omitted = [s for s in range(m + 1) if s * parity(d) + (m - s) * ep <= G]
    check(omitted == list(range(omitted[-1] + 1)) and 2 * omitted[-1] < m)
    for s in omitted:
        check((m - s) * (m - 2 * s) > D)
        if s >= 2:
            check(s * (m - 2 * s - k) > f)
        if sharp:
            if s * parity(d) - s * (s - 1) // 2 > f:
                continue
            check(2 * s < a)
            continue
        if 2 * s >= a:
            for t in range(c, b + 1):
                if s * parity(d) + (m - s - 1) * ep + t - c <= G:
                    check(t * t + (b + 1) ** 2 < R**2, n, m, s, t)
        for j in range(s + 1):
            if j * parity(d + 1) + (s - j) * parity(d) + (m - s) * ep <= G:
                check(3 * s + j < 2 * a, n, m, s, j)
    for y in (0, 1):
        u = m - y
        outsiders = n - u
        lo = u * outsiders - outsiders * (outsiders - 1) - f
        hi = 2 * k * (u // 2)
        check(0 < lo <= hi)
        for B in range(lo, hi + 1):
            forced = max(
                y * (m - 2 * y - k), u * outsiders - outsiders * (outsiders - 1) - B
            )
            g = min(2 * f - ep * outsiders, 2 * (f - forced))
            # At t=5 the savings at costs 2,3,4 total 30 per
            # exterior point. Keep one grid site per visited arc below 80.
            saving = sum(3 * (j - 1) * (5 - j) for j in range(2, 5))
            order = F(5 * B, k) - 2 * saving - 3 * (10 - (n < 80))
            check(order > u and g >= 0)
            if matching or (sharp and n == 71):
                # Enumerate every total number of marked tangencies.
                order += 12
                for tangents in range(u + 1):
                    actual = order - F(tangents, k)
                    check(
                        actual > u
                        and (u - R) * u * (actual - u)
                        >= (u + B + g - 2 * tangents) * actual
                    )
                    counts["tangents"] += 1
            bound = u - (u + B + g) * order / (u * (order - u))
            check(bound >= R, n, m, y, B, bound)
            counts["orders"] += 1

    for t in range(c, b + 1):
        q = t - c
        z = ceil(max(b + 1, min(H - t, 3 * t - 4 * t**3 / R**2))) - c
        for s in omitted:
            if sharp and s * parity(d) - s * (s - 1) // 2 > f:
                continue
            counts["levels"] += 1
            v0 = max(1, a - 2 * s)
            paid = (m - s - v0) * ep + v0 * parity(q) + s * parity(z)
            if paid > G:
                continue
            counts["arcs"] += 1
            other = t
            if sharp:
                other = c + max(x for x in range(q + 1) if paid + v0 * parity(x) <= G)
            h = m - t - other - 2 * s
            check(s < h, n, m, t, s)
            v = max(h, v0)
            inside = m - s
            # Common label is an endpoint. Use the minimum row
            # bound c+u at the opposite endpoint, u <= q.
            for u in range(q + 1):
                for r in range(inside - 2 * v + 1):
                    for B in range(v, min(inside - r - v, c + u + s - r) + 1):
                        A = inside - r - B
                        counts["endpoint"] += 1
                        good = (
                            r * m
                            + 3 * A * B
                            + r * r
                            + s * s
                            + 2 * s * B
                            + s * (m - c - z)
                        )
                        if m * m - good > D:
                            continue
                        allow = s
                        if r == 0 and s and B - c - u >= s:
                            if (A - B) ** 2 + (B - s) ** 2 + (s - A) ** 2 < 2 * R**2:
                                allow = 0
                        cross = s * max(A - k - allow, 0) + r * max(A - k - r, 0)
                        if sharp:
                            required = B - c - u
                            if required > s:
                                continue
                            if required > 0:
                                tail = r + s - required
                                norm2 = (
                                    (A - B) ** 2
                                    + (B - required) ** 2
                                    + (required - A) ** 2
                                )
                                if tail < R and norm2 < 2 * (R - tail) ** 2:
                                    cross = max(
                                        cross,
                                        s * (A - k)
                                        - 2 * s * (s - required)
                                        + r * max(0, A - k - r),
                                    )
                        if matching:
                            missing = B * (B - 1) // 2 - (n - inside) * (B // 2)
                            spare = G - max(2 * missing, B * parity(u))
                            check(max(A, cross) + max(cross, s * parity(z) + r) > spare)
                            continue
                        if 2 * cross + B * parity(u) > G:
                            continue
                        counts["rigid"] += 1
                        check(n < 80 and A < 2 * B and B > 1)
                        for loss in range((D - m * m + good) // 3 + 1):
                            if loss and loss < B - 1:
                                continue
                            check(not loss and A >= B)
                            inside_X = (A - B) * A - A - 2 * k * (A - B)
                            check(
                                2 * cross + B * parity(u) + inside_X > G,
                                n,
                                m,
                                t,
                                s,
                                A,
                                B,
                                u,
                            )
            # Common label is strictly interior.
            for r in range(inside - 2 * v - h + 1):
                for T in range(h, inside - 2 * v - r + 1):
                    for A in range(v, (inside - r - T) // 2 + 1):
                        B = inside - r - T - A
                        counts["interior"] += 1
                        spare = (
                            G
                            - T * ep
                            - s * parity(max(z, A + T - s - k))
                            - r * parity(max(0, A + B - r - s - k))
                        )
                        Q = min(A * B, A * T, B * T)
                        supply = 4 * Q + r * r + 2 * s * B + s * s
                        check((A + B) * (m - c) > supply + spare, n, m, t, s, A, B, T)


def audit_early():
    lo, hi = 75, 79
    counts = Counter()
    table = (61, 60, 62, 62, 64)
    cases = []
    for n in range(lo, hi + 1):
        start = table[n - lo]
        top = max(m for m in range(n) if m < 70 or m < 4 * (n - m) + 14)
        check(top == 69)
        for m in range(start, top + 1):
            verify(n, m, counts)
        cases.append((n, start, top + 1 - start))
    print("PASS independent fibres", lo, hi, dict(counts))
    return cases


def audit():
    counts = Counter()
    cases = []
    for n in range(80, 90):
        top = max(m for m in range(n) if m < 70 or m < 4 * (n - m) + 14)
        check(top == max(69, (4 * n + 13) // 5))
        for m in range(maximum(n) + 1, top + 1):
            verify(n, m, counts)
        cases.append((n, maximum(n) + 1, top - maximum(n)))
    check(sum(r[1] for r in cases) == 697 and sum(r[2] for r in cases) == 17)
    print("PASS independent fibres", dict(counts))
    return cases


if __name__ == "__main__":
    audit_early()
    audit()
