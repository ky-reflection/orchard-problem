"""Closed form checks for oval-492. No point or order search."""

from check_moment import Q, product, positive, shift, verify, comb


def cap():
    n = 492
    budget = 106 * n - 784
    verify(139 * (n + 20 - 139) > budget and comb(35, 2) > 573 - 4)
    verify(491 - 3 * 127 == 110 and 491 - 2 * 127 > 138 + 3 and 491 - 3 * 114 == 149)
    for lo, hi, x, L, required in [
        (123, 138, 3, 40, 1),
        (106, 122, 4, 40, -4668),
        (109, 122, 4, 80, 631),
        (106, 108, Q("6.5"), 80, 537),
    ]:
        margin = min((a + x) * (n - a) + L * a - budget for a in [lo, hi])
        print(lo, hi, x, L, margin)
        verify(margin >= required and lo + x > 106)
    verify(87 * 54 > 4668 and comb(11, 2) > 53)
    for X, A, jmin, R in [(0, 122, [2, 2, 2, 2], 520), (53, 124, [2, 2, 1, 1], 820)]:
        for m, j in enumerate(jmin, 3):
            overlap = 370 - 2 * (69 - 10 * m) - Q(2 * X, 5)
            upper = max(54 * m, (j - 1) * (A - 2) + 9 * (m - j + 1) * (7 - j))
            loss = (1 + 8 * m // j) * (70 - 10 * m)
            verify(overlap > upper and loss <= R)
            print("X", X, "m", m, "overlap", overlap, ">", upper, "loss", loss)
    verify(537 > 520 and 537 + 67 * 10 > 820)
    verify(384 - 1 > 99 + 195 and 573 - 106 < 40 * 20)
    print("external moment", positive([66 * 165, -66 - 165 - 169, 1], 384))


def diagonal():
    d = Q(45, 4)
    for a in [61, 105]:
        gap = (159 * (a - d) - 4670) * (a - d + 9) - (a - 9) * (a - 1) * a
        verify(gap > 0 and 338 - 6 * a < 0)
        print("diagonal", a, gap)
    verify(Q(83, 116) * 573 * 4 <= 1640 and Q(83, 116) * 573 / 2 <= 205)
    for lo, hi, den in [(21, 25, 33), (26, 28, 25), (29, 34, 20)]:
        # binom(L,2) - den * (2L-41) decreases throughout
        B = 5654 - 8 * comb(lo, 2)
        verify(hi <= 2 * den and comb(hi, 2) >= den * (2 * hi - 41) and B <= den * 128)
        print(lo, hi, B, den)
    for p in (33, 48):
        k = Q(p - 22, 20)
        j = 3 - k
        print(p, 420 * j + 1158 * k, 87 * j + 247 * k)
        verify(420 * j + 1158 * k >= 1640 and 87 * j + 247 * k >= 333)


def polynomial():
    b = [-1516, 199, 0]
    h = [13368, -1922, 20]
    l = [0, 48, 0]
    g = [x + 33 * (y - z) for x, y, z in zip(h, l, b)]
    print("left demand", positive([g[0], g[1] - 3000, g[2]], 492))
    verify(243**2 < 144 * 492 and 333**2 > 144 * 573)

    def quad(y, z):
        t = [6 * x + 45 * v for x, v in zip(y, z)]
        f = product(t, t)
        zz = product(z, z)
        for i in range(3):
            f[i + 1] -= 144 * zz[i] + 114480 * y[i] - 2241600 * z[i]
        return f

    print("left", positive(quad(g, l), 492))
    f = quad(h, b)
    print("centre", positive(f, 492))
    derivative = [666 * (6 * x + 45 * y) for x, y in zip(h, b)]
    derivative[1] -= 288 * b[0] + 114480 * 48 - 2241600
    derivative[2] -= 288 * b[1]
    print("slope", positive(derivative, 492))
    verify(shift(f, 491)[0] < 0)
    for n in [491, 492]:
        print(n, "centre x14400", shift(f, n)[0])


if __name__ == "__main__":
    cap()
    diagonal()
    polynomial()
    print("492..573 arithmetic OK")
