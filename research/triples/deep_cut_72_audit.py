"""Arithmetic replay of deep_cut_72.md using explicit tangent and heavy counts."""

from collections import Counter
from fractions import Fraction

SIZES = (
    (72, 57, 318),
    (73, 59, 351),
    (74, 59, 341),
    (75, 60, 347),
    (76, 60, 336),
    (77, 62, 368),
    (78, 61, 335),
    (79, 63, 366),
)


def require(value, *data):
    if not value:
        raise ValueError(data)


def direct(n, k, rate, stats):
    m = n - k
    c = k + 1
    f = n - (6 if n % 3 == 0 else 4)
    e = (n - 1) % 2
    G = 2 * f - e * k

    def par(x):
        return x + ((n - 1 - x) % 2)

    F = m + 2 * k * (m // 2) + G

    R = Fraction(rate, 10)
    require(0 < R < m - 1, n, m, R)
    for u in (m - 1, m):
        cap = 2 * f - max(e * (n - u), 2 * (m - u) * (2 * u - n))
        min_marks = (n - u) * (2 * u - n + 1) - f
        require(u >= 56 and min_marks > 0, n, m, u, min_marks)
        for marks in range((min_marks + 1) // 2, k * (u // 2) + 1):
            stats["marks"] += 1
            paid = max(0, min_marks + f - 2 * marks)
            g = min(cap, 2 * (f - paid))
            require(g >= 0, n, m, u, marks, g)
            for tangents in range(min(u, marks) + 1):
                stats["tangents"] += 1
                h = (10 * marks - tangents + k - 1) // k - 81
                D = u + g + 2 * (marks - tangents)
                require(
                    h > u and D * h * 10 <= u * (h - u) * (10 * u - rate),
                    n,
                    m,
                    u,
                    marks,
                    tangents,
                    h,
                    D,
                )
    R2 = R * R
    a = m - 2 * c - 6 - int(n == 78)
    H = m - 6 - int(n == 78)
    require(a > 2 and m - a < H, n, m, a, H)
    for num in range(m + 1):
        if num * (m - num) <= 2 * c * num + G:
            require(num >= a or num <= m - H, n, m, num, H, a)

    def short_arc(j):
        b = j + c
        if 2 * b >= H or b >= R:
            return False
        if 2 * b * b < R2:
            return True
        excess = (G - e * m) // a
        for i in range(excess + 1):
            x, y = c + e + 2 * i, c + e + 2 * (excess - i)
            if x * x + y * y >= R2 or (x * y + 2 * b * b - R2) ** 2 >= (R2 - x * x) * (
                R2 - y * y
            ):
                return False
        return True

    d = next(j for j in range(m) if not short_arc(j))
    require(d > 0, n, m, d)
    outside = [
        s
        for s in range(m + 1)
        if s * (par(d) - e) <= G - m * e and s * (2 * d + 1 - s) <= G
    ]
    for y in range(max(outside) + 1):
        require(
            (m - y) * (m - 2 * y) > F and (y <= 1 or y * (m - k - 2 * y) > f), n, m, y
        )

    def ends(s, z, p, q, v):
        for Y in range(v, c + q + s + 1):
            for X in range(max(v, m - c - q - 2 * s), m - s - Y + 1):
                stats["ends"] += 1
                t = m - s - X - Y
                w = s
                if (
                    t == 0
                    and Y >= s + q + c
                    and (X - Y) ** 2 + (Y - s) ** 2 + (X - s) ** 2 < 2 * R2
                ):
                    w = 0
                outside_cost, inside_cost = max(0, X - w - k), max(0, X - t - k)
                left = G - s * par(max(outside_cost, z)) - t * par(inside_cost)
                # All M allowed by the total-failure inequality.
                bound = (
                    F
                    - s * (c + z)
                    - X * m
                    - Y * m
                    + 3 * X * Y
                    + 2 * s * Y
                    + s * s
                    + t * t
                )
                for M in range(min(X * Y, bound // 3) + 1):
                    if 0 < M < Y - 1 or (M == 0 and X < Y):
                        continue
                    stats["M"] += 1
                    need = (
                        max(0, (X - Y) * (X - 2 * k) - X) if not M and X < 2 * Y else 0
                    )
                    A = max(
                        X * par(p),
                        X * (m - c - 2 * Y) + 2 * M - t * t - s * s,
                        t * inside_cost + s * outside_cost + need,
                    )
                    B = max(
                        Y * par(q),
                        Y * par(m - X - 2 * s - c),
                        Y * (m - X - 2 * s - c) + M,
                    )
                    require(A + B > left, "endpoint", n, m, s, p, q, X, Y, M)

    def middle(s, z, h, v):
        for T in range(h, m - s - 2 * v + 1):
            for X in range(v, m - s - v - T + 1):
                for Y in range(v, m - s - T - X + 1):
                    stats["middle"] += 1
                    r = m - s - X - Y - T
                    inside_cost = max(0, X + Y - k - s - r)
                    outside_cost = max(0, min(X, Y) + T - k - s)
                    if 2 * (s * outside_cost + r * inside_cost) > G:
                        continue
                    left = (
                        G - s * par(max(outside_cost, z)) - r * par(inside_cost) - e * T
                    )
                    for Q in range(min(X * Y, T * X, T * Y), -1, -1):
                        stats["Q"] += 1
                        right = 4 * Q + 2 * s * max(X, Y) + r * r + s * s + left
                        if right < (m - c) * (X + Y):
                            break
                        require(
                            e
                            and s == 1
                            and r == 0
                            and n == 78
                            and X == 20
                            and X == Y == T == k + 3
                            and X * Y - Q < X - 1,
                            "interior",
                            n,
                            m,
                            X,
                            Y,
                            T,
                            Q,
                        )
                        for marks in range(X // 2 + 1):
                            if 2 * marks == X and marks > 9:
                                continue
                            loss = 2 * X * (X - 1) - X - 4 * k * marks
                            require(
                                loss + T + outside_cost > G,
                                n,
                                m,
                                X,
                                marks,
                                loss,
                                T,
                                outside_cost,
                            )

    for s in outside:
        for p in range(d):
            for q in range(d):
                stats["pivots"] += 1
                t = c + max(p, q)
                h = m - 2 * c - p - q - 2 * s
                low = d
                forced = H - t
                if 4 * t * t >= R2:
                    forced = min(
                        forced,
                        next(i for i in range(m + 1) if (3 * t - i) * R2 <= 4 * t**3),
                    )
                low = max(low, forced - c)
                small = c + min(p, q)
                if n == 79 and small <= 19 and 25 <= t <= 27:
                    lhs = 29 * R2 - small * (R2 - 2 * t * t)
                    require(
                        4 * t * t * (R2 - t * t) * (R2 - small * small) > lhs * lhs
                        and H - t >= 30,
                        n,
                        t,
                        small,
                    )
                    low = max(low, 30 - c)
                high = next(i for i in range(low, m + 1) if (c + i) ** 2 + t * t >= R2)
                pivots = set()
                for j in range(s + 1):
                    lower = a - (3 * s + j) // 2
                    if n == 75:
                        lower = min(
                            num - min((3 * s + j) // 2, s + G - num * (m - num - 2 * c))
                            for num in range(a, m + 1)
                            if num * (m - num - 2 * c) <= G
                        )
                    require(lower >= 1, n, s, j, lower)
                    if 2 * j * high > G + j * (j - 1):
                        continue
                    if 2 * (s * low + j * (high - low)) > G + s * (s - 1):
                        continue
                    room = G - (m - s) * e - s * par(low) - j * (par(high) - par(low))
                    unit = par(p) + par(q) - 2 * e
                    if room < lower * unit:
                        continue
                    require(h > s, n, m, s, p, q, j, h)
                    if room >= h * unit:
                        pivots.add(max(lower, h))
                for size in pivots:
                    ends(s, low, p, q, size)
                    if p <= q:
                        middle(s, low, h, size)
    stats["sizes"] += 1


def verify():
    stats = Counter()
    for n, m, rate in SIZES:
        direct(n, n - m, rate, stats)
    return stats


if __name__ == "__main__":
    print("PASS direct angular extension", dict(verify()))
