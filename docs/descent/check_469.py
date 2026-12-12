"""Closed form checks for mesh-469. No point or order search."""

from check_moment import Q, product, positive, shift, verify, comb


def cap():
    n = 469
    budget = 106 * n - 784
    verify(141 * (n + 20 - 141) > budget and comb(32, 2) > 491 - 4)
    verify(468 - 3 * 129 >= 40 and 468 - 2 * 129 >= 143 and 468 - 3 * 113 >= 128)
    for lo, hi, x, L, R, X in [
        (125, 140, 3, 40, 0, 0),
        (106, 124, 4, 40, 0, 0),
        (113, 124, 4, 70, 410, 0),
        (111, 112, 4, 70, 410, 10),
        (111, 112, 4, 80, 520, 0),
    ]:
        margin = min((a + x) * (n - a) + L * a - budget - R + 67 * X for a in [lo, hi])
        print(lo, hi, x, L, R, X, margin)
        verify(lo + x > 106 and (margin == -4760 if lo == 106 else margin > 0))
    verify(Q(173, 2) * 56 > 4760 and comb(12, 2) > 55)
    for T, A, X, k, js, R in [
        (70, 124, 55, 345, [2, 2, 1], 410),
        (80, 112, 0, 357, [2, 2, 2, 2], 520),
    ]:
        top = T // 10 - 2
        verify(2 * (A - 1) + T - 31 < k)
        for m, j in enumerate(js, 3):
            overlap = k - 2 * (T - 11 - 10 * m) - Q(2 * X, 5)
            upper = max(
                9 * m * top, (j - 1) * (A - 2) + 9 * (m - j + 1) * (top - j + 1)
            )
            loss = (1 + 8 * m // j) * (T - 10 - 10 * m)
            print(T, m, overlap, upper, loss)
            verify(overlap > upper and loss <= R)


def diagonal():
    d = Q(56, 5)
    for a in [61, 110]:
        gap = (163 * (a - d) - 4910) * (a - Q(8, 5)) - (a - 9) * (a - 1) * a
        verify(gap > 0 and 346 - 6 * a < 0)
        print("diagonal", a, gap)
    verify(Q(85, 116) * 491 * 4 <= 1440 and Q(85, 116) * 491 / 2 <= 180)
    for lo, hi, den in [(20, 24, 30), (25, 31, 20)]:
        B = 4834 - 8 * comb(lo, 2)
        verify(hi <= 2 * den and comb(hi, 2) >= den * (2 * hi - 39) and B <= den * 122)
        print(lo, hi, B, den)
    for p in (31, 46):
        k = Q(p - 22, 20)
        j = 3 - k
        print(p, 420 * j + 1158 * k, 87 * j + 247 * k)
        verify(420 * j + 1158 * k >= 1440 and 87 * j + 247 * k >= 302)


def polynomial():
    b = [-1516, 199, 0]
    h = [13368, -1922, 20]
    l = [0, 46, 0]
    g = [x + 31 * (y - z) for x, y, z in zip(h, l, b)]
    print("left demand", positive([g[0], g[1] - 2841, g[2]], 469))
    verify(64 * 38**2 < 225 * 469 and 64 * 53**2 > 225 * 491)

    def quad(y, z):
        t = [8 * (x + 7 * v) for x, v in zip(y, z)]
        f = product(t, t)
        zz = product(z, z)
        for i in range(3):
            f[i + 1] -= 225 * zz[i] + 208640 * y[i] - 3928000 * z[i]
        return f

    print("left", positive(quad(g, l), 469))
    f = quad(h, b)
    print("centre", positive(f, 469))
    derivative = [6784 * (x + 7 * y) for x, y in zip(h, b)]
    derivative[1] -= 450 * b[0] + 208640 * 46 - 3928000
    derivative[2] -= 450 * b[1]
    print("slope", positive(derivative, 469))
    verify(shift([g[0], g[1] - 2841, g[2]], 468)[0] == -7964)


if __name__ == "__main__":
    cap()
    diagonal()
    polynomial()
    print("469..491 arithmetic OK")
