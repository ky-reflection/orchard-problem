"""Rational arithmetic for the incidence chord. No combinatorial search."""

from check_moment import shift, positive, product, Q, comb, verify


def cap():
    n = 574
    budget = 106 * n - 784
    verify(131 * (n + 20 - 131) > budget and comb(35, 2) > 592 - 4)
    verify(n - 1 - 4 * 119 >= 50 and n - 1 - 3 * 119 >= 134 and n - 1 - 5 * 103 >= 58)
    verify(n - 1 - 4 * 114 == 117 and n - 1 - 5 * 99 >= 60)
    for lo, hi, L, extra in [
        (115, 130, 50, 4),
        (111, 112, 58, 5),
        (113, 114, 58, 4),
        (106, 110, 80, 5),
    ]:
        margin = min((n - a) * (a + extra) + L * a - budget for a in [lo, hi])
        verify(margin > 0 and lo + extra > 106)
        print("component", lo, hi, "minimum margin", margin)
    verify(margin == 368 and 368 + 72 * 30 > 20 * 110 and 420 > 4 * 30)
    for lo, hi, A, j, count in [
        (0, 0, 110, 5, 17),
        (10, 10, 110, 4, 29),
        (15, 29, 124, 3, 57),
    ]:
        o = n - hi // 2 - 58
        maximum = max([441] + [2 + i * (A - 2) + 9 * (7 - i) ** 2 for i in (1, j - 1)])
        verify(maximum < o)
        verify(1 + 8 * comb(7, 2) // comb(j, 2) == count)
        verify(368 + 72 * lo > 20 * count)
        print("X", lo, hi, "overlap", o, ">", maximum, "loss", 20 * count)


def chord():
    d = Q(17, 4)
    verify(324 - 6 * 61 < 0)
    for a in (61, 105):
        gap = (152 * (a - d) - 5730) * (a + 9 - d) - (a - 9) * (a - 1) * a
        verify(gap > 0)
        print("chord endpoint", a, gap)
    b = [-Q(379, 5), Q(199, 20)]
    h = [Q("668.4"), -Q("96.1"), 1]
    w = [2 * x / 3 for x in b] + [0]
    print("three n", positive([h[0] - 40 * b[0], h[1] - 40 * b[1] + 120 - 202, 1], 574))
    verify(202 * ((101 + d) ** 2 - 9 * 592) / 101**2 - 152 + Q(5730, 101) > 0)
    verify((40 + 2 * d / 3) ** 2 < 4 * 574 < 4 * 592 < (52 + 2 * d / 3) ** 2)
    t = [x + d * y for x, y in zip(h, w)]
    f = product(t, t)
    ww = product(w, w)
    for i in range(3):
        f[i + 1] -= 9 * ww[i] + 152 * h[i] - 5730 * w[i]
    print("central polynomial in n-574", positive(f, 574))
    v = [2 * x * (52 + 2 * d / 3) for x in t]
    v[1] -= 12 * w[0] + 152 * 52 - 3820
    v[2] -= 12 * w[1]
    print("derivative in n-574", positive(v, 574))
    verify(shift(f, 573)[0] < 0)
    for n in (573, 574):
        print(n, "signed test", shift(f, n)[0])
    print("574 through 592: arithmetic OK")


if __name__ == "__main__":
    cap()
    chord()
