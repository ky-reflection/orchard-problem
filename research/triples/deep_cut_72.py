"""Large-cubic extensions for n=72,...,79. See deep_cut_72.md."""

from collections import Counter
from fractions import Fraction
from math import ceil

from deep_cut_80 import first as base
from deep_cut_96 import Region, ceil_sqrt, check

# n : (first excluded m, 10 R).
TABLE = {
    72: (57, 318),
    73: (59, 351),
    74: (59, 341),
    75: (60, 347),
    76: (60, 336),
    77: (62, 368),
    78: (61, 335),
    79: (63, 366),
}


def first(n):
    return TABLE[n][0]


class SmallRegion(Region):
    def __init__(self, n, counts):
        self.counts = counts
        self.n = n
        m, rate = TABLE[n]
        self.R = Fraction(rate, 10)
        self.m = m
        self.k = n - m
        self.c = self.k + 1
        self.f = n - 4 - 2 * (n % 3 == 0)
        self.eps = int(n % 2 == 0)
        self.g = 2 * self.f - self.k * self.eps
        self.D = self.c * m + self.g - self.k * (m % 2)
        check(m <= base(n) <= m + 1 and 0 < self.R < m - 1, n, m, base(n), self.R)

    def spectrum(self):
        k, f, m = self.k, self.f, self.m
        for y in (0, 1):
            u = m - y
            lo = (k + y) * (u - k - y + 1) - f
            hi = k * (u - u % 2)
            g = min(2 * f - self.eps * (k + y), 2 * f - 2 * y * (m - 2 * y - k))
            mid = lo + Fraction(g, 2)
            # This checks tangent cancellation for the entire interval.
            hmin = Fraction(5 * lo, k) - 81
            check(
                56 <= u
                and 0 < lo <= mid <= hi
                and hmin > u
                and 2 * k * (hmin - u) >= u + hi + g,
                m,
                k,
                y,
                lo,
                mid,
                hi,
                hmin,
            )
            for b in (lo, mid, hi):
                h = Fraction(5 * b, k) - 81
                d = u + b + min(g, 2 * (b - lo))
                check((u - self.R) * u * (h - u) >= d * h, m, k, y, b, h, d)
                self.counts["spectral endpoints"] += 1

    def run(self):
        self.spectrum()
        n, m, c, G, R = self.n, self.m, self.c, self.g, self.R
        par = self.parity
        gap = 6 + int(self.k == 17)
        M, H = 2 * c + gap, m - gap
        check(
            M + 1 < H and all((x - 2 * c) * (m - x) > G for x in range(M + 1, H)),
            n,
            m,
            M,
            H,
        )
        a = m - M
        v = c + self.eps
        w = v + 2 * ((G - m * self.eps) // a)

        def safe_arc(b):
            if 2 * b * b < R * R:
                return True
            return (
                b < R
                and v * v + w * w < R * R
                and (2 * b * b + v * w - R * R) ** 2 < (R * R - v * v) * (R * R - w * w)
            )

        b = max(i for i in range((H + 1) // 2) if safe_arc(i))
        d = b + 1 - c
        check(d > 0 and a > 2, n, m, b, a)
        s0 = max(
            i
            for i in range(m + 1)
            if i * par(d) + (m - i) * self.eps <= G and i * (2 * d + 1 - i) <= G
        )
        check(
            (m - s0) * (m - 2 * s0) > self.D
            and all(y * (m - 2 * y - self.k) > self.f for y in range(2, s0 + 1)),
            n,
            m,
            s0,
        )
        self.counts["sizes"] += 1
        cases = set()
        for s in range(s0 + 1):
            for q in range(d):
                t = c + q
                far = ceil_sqrt(R * R - t * t) - c
                strong = H - t - c
                if 2 * t >= R:
                    strong = min(strong, ceil(3 * t - 4 * t**3 / (R * R)) - c)
                for j in range(s + 1):
                    self.counts["layers"] += 1
                    low = a - (3 * s + j) // 2
                    if n == 75:
                        # A translation represented by exactly 22 pairs
                        # can have at most six double incidences.
                        check(a == 22 and G - a * (M - 2 * c) == 6, s, j, a)
                        low = max(low, min(low + 1, a - s - 6))
                    check(low > 0, n, m, s, j, low)
                    for p in range(q + 1):
                        z = max(d, strong)
                        if n == 79 and p <= 2 and 8 <= q <= 10:
                            # The asymmetric sine test at radius 36.6.
                            check(
                                10 * R == 366
                                and H - t >= 30
                                and 54**2 * (R * R - 27**2) * (R * R - 19**2)
                                > (29 * R * R - (R * R - 2 * 27**2) * 19) ** 2,
                                n,
                                m,
                                t,
                                R,
                            )
                            z = max(z, 13)
                        high = max(z, far)
                        paid = j * par(high) + (s - j) * par(z) + (m - s) * self.eps
                        if (
                            paid > G
                            or 2 * (j * high + (s - j) * z) - s * (s - 1) > G
                            or 2 * j * high - j * (j - 1) > G
                        ):
                            continue
                        h = m - 2 * c - p - q - 2 * s
                        size = max(low, h if h > s else 0)
                        if paid + size * (par(p) + par(q) - 2 * self.eps) > G:
                            continue
                        check(h > s, "partner", n, m, s, p, q, j)
                        cases.add((s, p, q, z, h, size))
        for s, p, q, z, h, size in cases:
            self.counts["arcs"] += 1
            self.interior(s, z, h, size)
            for left, right in {(p, q), (q, p)}:
                self.endpoint(s, left, right, z, size)

    def interior(self, s, z, h, size):
        m, k = self.m, self.k
        for a in range(size, m - s - size - h + 1):
            for b in range(a, m - s - a - h + 1):
                for t in range(h, m - s - a - b + 1):
                    self.counts["interior"] += 1
                    r = m - s - a - b - t
                    out = max(0, a + t - s - k)
                    mid = max(0, a + b - r - s - k)
                    if 2 * (s * out + r * mid) > self.g:
                        continue
                    rest = (
                        s * self.parity(max(z, out))
                        + r * self.parity(mid)
                        + t * self.eps
                    )
                    need = (
                        (a + b) * (m - self.c)
                        - r * r
                        - 2 * s * b
                        - s * s
                        + rest
                        - self.g
                    )
                    if 4 * min(a * b, a * t, b * t) < need:
                        continue
                    self.counts["equal"] += 1
                    check(
                        self.n == 78
                        and s == 1
                        and r == 0
                        and a == b == t == 20
                        and k == 17
                        and need > 4 * (a * a - a + 1),
                        self.n,
                        m,
                        a,
                        b,
                        t,
                        s,
                        r,
                        need,
                    )
                    check(
                        2 * a * (a - 1) - a - 2 * k * (a - 1) + t + out > self.g,
                        self.n,
                        a,
                        out,
                    )


def verify():
    counts = Counter()
    for n in range(72, 80):
        SmallRegion(n, counts).run()
    return counts


if __name__ == "__main__":
    print("PASS angular extension", dict(verify()))
