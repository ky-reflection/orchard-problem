"""Exact endpoint and polynomial checks, no configuration search."""

from fractions import Fraction as Q
from math import comb


def verify(value):
    if not value:
        raise AssertionError("arithmetic check failed")


def shift(coeffs, n):
    return [
        sum(c * comb(i, j) * n ** (i - j) for i, c in enumerate(coeffs) if i >= j)
        for j in range(len(coeffs))
    ]


def product(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def positive(a, n):
    z = shift(a, n)
    verify(min(z) > 0)
    return [str(x) for x in z]


def bounds():
    n = 648
    verify(126 * (n + 20 - 126) > 106 * n - 784)
    verify(comb(51, 2) > 1240 - 4 and comb(41, 2) > 810 - 4)
    # n-1 >= 20+20 sqrt(2n)
    positive([441, -842, 1], 1241)
    verify(n - 1 - 5 * 114 >= 60 and n - 1 - 4 * 114 > 130)
    for a in (109, 125):
        margin = (n - a) * (a + 5) + 60 * a - 106 * n + 784
        verify(margin > 0 and a + 5 > 106)
        print("component", a, "margin", margin)
    # Full cycles: 3(N-7)(3N-8)-4N(2N-7)
    verify([168, -87 + 28, 9 - 8] == product([-3, 1], [-56, 1]))
    verify(108 // 2 <= 56)
    for d, y, x in [(46, 2145, 453), (58, 2145, 453), (72, 3105, 661)]:
        k = Q(d - 22, 20)
        j = 3 - k
        verify(min(j, k) >= 0 and 10 * j + 30 * k == 8 + d and 106 * j + 305 * k > 4)
        verify(
            (106 * j + 305 * k - 4) * 6 - 216 * j - 672 * k + 24
            == 420 * j + 1158 * k
            >= y
        )
        verify(106 * j + 305 * k - 4 - 19 * j - 58 * k + 4 == 87 * j + 247 * k >= x)
        print("d", d, "deductions", 420 * j + 1158 * k, 87 * j + 247 * k)
    verify(4 * 810 < 58**2)
    verify(Q(70, 116) * 810 * 4 <= 1956 and Q(70, 116) * 810 / 2 <= 245)
    verify(comb(28, 2) == 378 and 8100 - 76 - 8 * 378 == 5000)
    verify(product([-40, 1], [-81, 1]) == [54 * 60, -121, 1] and Q(5000, 30) <= 167)
    verify(1956 <= 2145 and 245 + 167 <= 453)
    verify(4 * Q(44, 116) * 1240 <= 1882 and Q(44, 116) * 1240 / 2 <= 236)
    verify(comb(41, 2) == 820 and 12400 - 76 - 8 * 820 == 5764)
    verify(5764 * 20 <= 141 * 820 and 1882 <= 3105 and 141 + 236 <= 661)


def final():
    b = [-4 * Q(199, 20) - 36, Q(199, 20)]
    u = [-26, Q(13, 2)]
    t = [-4, 1]
    for i in (0, 1):
        verify(10 * b[i] + u[i] == 106 * t[i] - 360 * (i == 0))
        verify(30 * b[i] + u[i] == 305 * t[i] - 1080 * (i == 0))
    c = product([-(46**2), 4], b)
    c[1] -= 46 * 99
    print("chord", positive(c, 648))

    def target(r):
        return [-i - r * b[i] - 3 * u[i] + 4 * t[i] for i in (0, 1)] + [1]

    h = target(8)
    verify(h == [Q("668.4"), -Q("96.1"), 1])
    g = h.copy()
    g[1] -= 99
    print("H-99n", positive(g, 648))
    p = product(h, g)
    for i, v in enumerate(product(b, b)):
        p[i + 1] -= 4 * v
    print("final polynomial in n-648", positive(p, 648))
    verify(shift(p, 647)[0] < 0)
    print("647 signed test", shift(p, 647)[0])
    print("large-range polynomial in n-811", positive(target(80), 811))
    print("648 onward: arithmetic OK")


if __name__ == "__main__":
    bounds()
    final()
