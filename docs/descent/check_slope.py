"""Polynomial certificates for slope-529.md. Endpoints and fixed formulas only."""

from check_moment import shift, positive, product, Q, comb, verify


def cap():
    n = 529
    budget = 106 * n - 784
    verify(135 * (n + 20 - 135) > budget and comb(35, 2) > 573 - 4)
    verify(n - 1 - 3 * 123 == 159 and n - 1 - 4 * 114 == 72)
    for lo, hi, L, extra, X in [
        (120, 134, 40, 4, 0),
        (116, 119, 50, 4, 0),
        (106, 115, 50, 4, 40),
        (106, 115, 80, 6, 0),
    ]:
        gap = min((n - a) * (a + extra) + L * a - budget + 87 * X for a in (lo, hi))
        verify(gap > 0 and lo + extra > 106)
        print(lo, hi, L, extra, X, gap)
    verify(gap == 566)
    verify(529 - 19 - 160 == 350 > max(225, 124 + 144, 246 + 81) == 327)
    verify(1 + 8 * comb(5, 2) // 3 == 27)
    for A, b0, j, allow in [(115, 0, 4, 420), (124, 19, 3, 820)]:
        for b in (5, 6, 7):
            common = n - b0 - 2 * (79 - 10 * b)
            limit = max(
                9 * b * 7,
                A + 9 * (b - 1) * 6,
                2 + (j - 1) * (A - 2) + 9 * (b - j + 1) * (7 - j + 1),
            )
            q = 1 + 8 * comb(b, 2) // comb(j, 2)
            verify(limit < common and q * (80 - 10 * b) <= allow)
            print(A, b, common, limit, q, q * (80 - 10 * b))
    verify(54 + 420 < 566 and 54 + 820 < 566 + 72 * 10)


def rates():
    for a in (65, 105):
        verify(2 * Q(a, 3) - Q(15, 2) <= Q(3 * a - 46, 4))
        gap = (670 * (3 * a - 46) - 51350) * (3 * a - 22) - 36 * (a - 9) * a * (a - 1)
        verify(gap > 0 and 12780 - 216 * a < 0)
        print("diagonal", a, gap)
    verify(Q(79, 116) * 573 * 4 <= 1562 and Q(79, 116) * 573 / 2 <= 196)
    verify(comb(23, 2) == 253 and 5730 - 76 - 8 * 253 == 3630 and 3630 < 152 * 24)
    verify(comb(34, 2) >= 24 * (2 * 34 - 45))
    for p in [37, 52]:
        k = Q(p - 22, 20)
        verify(
            420 * (3 - k) + 1158 * k >= 1813 > 1562
            and 87 * (3 - k) + 247 * k >= 381 > 196 + 152
        )


def slopes():
    # u = 20*g, t = 20*v
    b = [-1516, 199, 0]
    h = [13368, -1922, 20]
    l = [0, 47, 0]
    u = [x + 37 * (y - z) for x, y, z in zip(h, l, b)]
    print("left budget", positive([4 * x - 269 * y for x, y in zip(u, l)], 529))
    verify(269 * 47 > 4 * 20 * 158 and 194**2 < 81 * 529 and 254**2 > 81 * 573)

    def poly(u, t):
        d = [4 * x + 46 * y for x, y in zip(u, t)]
        f = product(d, d)
        tt = product(t, t)
        for i in range(3):
            f[i + 1] -= 81 * tt[i] + 53600 * u[i] - 1027000 * t[i]
        return f

    print("left", positive(poly(u, l), 529))
    f = poly(h, b)
    print("centre", positive(f, 529))
    derivative = [508 * (4 * x + 46 * y) for x, y in zip(h, b)]
    derivative[1] -= 162 * b[0] + 53600 * 52 - 1027000
    derivative[2] -= 162 * b[1]
    print("slope", positive(derivative, 529))
    verify(shift(f, 528)[0] < 0)
    for n in [528, 529]:
        print(n, "centre x400", shift(f, n)[0])


if __name__ == "__main__":
    cap()
    rates()
    slopes()
    print("529..573 arithmetic OK")
