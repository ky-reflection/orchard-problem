"""Large cubics at sizes 64 through 71. See deep_cut_64.md."""

from collections import Counter
from fractions import Fraction
from math import ceil


FIRST = (52, 53, 53, 55, 55, 57, 56, 58)


def first(n):
    if not 64 <= n <= 71:
        raise ValueError(n)
    return FIRST[n - 64]


def params(n, m):
    if (n, m) in ((64, 52), (66, 53)):
        return 87, 22
    if (n, m) == (71, 58):
        return 104, 24
    return 90, 23


def require(ok, *vals):
    if not ok:
        raise ArithmeticError(vals)


def near_full(n, m, stats):
    k = n - m
    require(k in (1, 2) and m >= 62)
    cap = m * (k + 3) + 2 * k - 8
    require(cap <= 5 * m - 4 < 6 * (m - 6) and 10 < m - 5)
    require(3 * (m - 12) > 2 * n - 8)
    for s in range(3):
        u = m - s
        inserted = k + s
        require(u >= 60 and u * (u - s) > cap and 6 * (u - 5) > 5 * u)
        for r in range(6):
            lower = (
                2 * inserted * (u - inserted - 18) - 4 + r * (u - r - 6 * inserted - 12)
            )
            require(lower > 0, n, m, s, r)
            stats["insertions"] += 1


def angular(n, m, stats):
    k = n - m
    c = k + 1
    eps = 1 - n % 2
    f = n - 4 - 2 * (n % 3 == 0)
    G = 2 * f - eps * k
    D = c * m + G - k * (m % 2)
    rr, b = params(n, m)
    R = Fraction(rr, 3)
    M = 2 * c + 6
    H = m - 6
    a = m - M
    d = b + 1 - c

    def par(x):
        return x + (x - eps) % 2

    require(
        k >= 3
        and m >= 52
        and 0 < R < m - 1
        and c <= b < R
        and 2 * b < H
        and M < H
        and a > 2,
        n,
        m,
    )
    require(all((x - 2 * c) * (m - x) > G for x in range(M + 1, H)), n, m)

    for y in (0, 1):
        u = m - y
        ell = k + y
        lo = ell * (u - ell + 1) - f
        hi = k * (u - u % 2)
        g = min(2 * f - eps * ell, 2 * (f - y * (u - ell)))
        require(u >= 51 and 0 < lo <= hi and 0 <= g and 5 * lo > k * (u + 87), n, m)
        for B in (lo, hi, min(hi, lo + Fraction(g, 2))):
            h = 5 * B - 87 * k
            failure = u + B + min(g, 2 * (B - lo))
            require((3 * u - rr) * u * (h - u * k) >= 3 * failure * h, n, m, y, B)
            stats["spectral endpoints"] += 1

    if 2 * b * b >= R * R:
        x = c + eps
        y = x + 2 * ((G - eps * m) // a)
        require(
            x * x + y * y < R * R
            and (x * y + 2 * b * b - R * R) ** 2 < (R * R - x * x) * (R * R - y * y),
            n,
            m,
        )
        stats["extended arcs"] += 1
    require(par(d) > eps)
    largest = (G - eps * m) // (par(d) - eps)
    require(2 * largest < m)
    for s in range(largest + 1):
        require(
            (m - s) * (m - 2 * s) > D and (s < 2 or s * (m - k - 2 * s) > f), n, m, s
        )
        rest = G - s * par(d) - (m - s) * eps
        if 2 * s >= a:
            top = min(b, c + rest + eps)
            require(top * top + (b + 1) ** 2 < R * R, n, m, s, top)
            extra = par(d + 1) - par(d)
            far = min(s, rest // extra) if extra else s
            require(3 * s + far < 2 * a, n, m, s, far)
        for t in range(c, b + 1):
            stats["levels"] += 1
            z = max(d, min(H - t, ceil(3 * t - 4 * t**3 / (R * R))) - c)
            v0 = max(1, a - 2 * s)
            if v0 * par(t - c) + (m - s - v0) * eps + s * par(z) > G:
                continue
            h = m - 2 * (s + t)
            require(h > s, n, m, s, t)
            stats["arcs"] += 1
            v = max(h, v0)
            for A in range(max(v, m - t - 2 * s), m - s - v + 1):
                for B in range(v, m - s - A + 1):
                    r = m - s - A - B
                    u = max(0, m - A - 2 * s - c)
                    require(u <= t - c)
                    stats["endpoint"] += 1
                    fail = (
                        A * (m - 2 * B)
                        + B * (m - A - 2 * s)
                        - r * r
                        - s * s
                        + s * (c + z)
                    )
                    if fail > D:
                        continue
                    w = s
                    if (
                        not r
                        and B >= s + t
                        and A * A + B * B + s * s - A * B - A * s - B * s < R * R
                    ):
                        w = 0
                    cross = s * max(0, A - w - k) + r * max(0, A - r - k)
                    require(2 * cross + B * par(u) > G, n, m, s, t, A, B)
            for A in range(v, (m - s - h) // 2 + 1):
                for B in range(A, m - s - h - A + 1):
                    for T in range(h, m - s - A - B + 1):
                        r = m - s - A - B - T
                        paid = (
                            s * par(max(z, A + T - s - k))
                            + r * par(max(0, A + B - r - s - k))
                            + T * eps
                        )
                        supplies = (
                            4 * min(A * B, A * T, B * T) + r * r + 2 * s * B + s * s
                        )
                        require(
                            (A + B) * (m - c) + paid > G + supplies, n, m, s, t, A, B, T
                        )
                        stats["interior"] += 1
    stats["sizes"] += 1


def verify():
    stats = Counter()
    for n in range(64, 72):
        for m in range(first(n), n):
            if n - m <= 2:
                near_full(n, m, stats)
            else:
                angular(n, m, stats)
    return stats


if __name__ == "__main__":
    print("PASS large cubics 64-71", dict(verify()))
