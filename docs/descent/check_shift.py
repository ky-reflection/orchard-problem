"""Endpoint arithmetic for the shifted moment, using rational coefficients."""

from check_moment import shift, positive, product, Q, comb, verify


def cap():
    n = 593
    budget = 106 * n - 784
    verify(130 * (n + 20 - 130) > budget and comb(37, 2) > 647 - 4)
    verify(n - 1 - 4 * 118 >= 120 and n - 1 - 3 * 118 >= 133 and n - 1 - 5 * 101 >= 60)
    for lo, hi, L, extra in [
        (113, 115, 50, 5),
        (116, 129, 50, 4),
        (110, 112, 60, 5),
        (106, 109, 80, 5),
    ]:
        margin = min((n - a) * (a + extra) + L * a - budget for a in [lo, hi])
        verify(margin > 0 and lo + extra > 106)
        print("component", lo, hi, "minimum margin", margin)
    verify(margin == 463 and 463 + 72 * 30 > 20 * 109 and 420 > 4 * 30)
    verify(593 - 14 - 2 * 29 == 521 > 441)
    for A, j, count, x in [(109, 5, 17, 0), (124, 4, 29, 10)]:
        verify(max(2 + i * (A - 2) + 9 * (7 - i) ** 2 for i in (1, j - 1)) < 521)
        verify(1 + 8 * comb(7, 2) // comb(j, 2) == count)
        verify(463 + 72 * x > 20 * count)


def local():
    # Three small colours: 2/3 v(v+w) minus the losses, w >= v-21.
    verify(2 * (57 - 21) / 3 > Q(11, 6))
    z = [Q(-21), Q(1)]
    positive(
        [
            product(z, z)[i] / 3 - Q(11, 6) * (z + [0])[i] - Q(17, 6) * (i == 1)
            for i in range(3)
        ],
        57,
    )
    verify(Q(7, 6) * 57 - 32 - 3 * Q(35, 6) ** 2 / 4 > 0)
    for s in (0, 4):
        v = [-s, 1]
        k = [-Q(17, 6), Q(2, 3)]
        kv = product(k, v)
        vv = product(v, v)
        f = product([-12, 1], [-12, 1])
        g = product([-8, 1], v)
        for diff in [
            [kv[i] - Q(vv[i], 2) - Q(f[i], 6) - 8 * (i == 0) for i in range(3)],
            [kv[i] - Q(vv[i], 8) - Q(g[i], 2) - 8 * (i == 0) for i in range(3)],
        ]:
            verify(min(shift(diff, 61)) >= 0 and shift(diff, 61)[0] > 0)
    verify(
        Q(4 * 24, 3) <= Q(2 * 61, 3) - Q(17, 6)
        and 3 * 52 - 23 == 2 * (Q(4 * 52, 3) - Q(17, 6))
    )
    print("cyclic, split and complete-orbit endpoint inequalities OK")


def diagonal():
    d = Q(17, 4)
    a = 105
    D = Q((a - 9) * a * (a - 1)) / ((a - d) * (a - d + 9))
    verify(D < 95)
    print("diagonal coefficient", D)
    verify(4 * 647 < 52**2)
    for p in [40, 52]:
        k = Q(p - 22, 20)
        j = 3 - k
        verify(420 * j + 1158 * k >= 1924 and 87 * j + 247 * k >= 405)
    verify(Q(76, 116) * 647 * 4 <= 1696 and Q(76, 116) * 647 / 2 <= 212)
    verify(
        comb(25, 2) == 300
        and 6470 - 76 - 8 * 300 == 3994
        and comb(36, 2) >= 25 * (2 * 36 - 48)
        and 3994 < 160 * 25
    )
    verify(1696 < 1924 and 212 + 160 < 405)
    b = [-Q(379, 5), Q(199, 20)]
    w = [2 * x / 3 for x in b]

    def test(h):
        g = h.copy()
        g[0] += d * w[0]
        g[1] += d * w[1]
        f = product(g, g) + [0] * (3 - len(g))
        for i, x in enumerate(product(w, w)):
            f[i + 1] -= 9 * x + 95 * (h + [0])[i]
        return f

    c = test([40 * b[0], 95 + 40 * b[1]])
    print("negative chord test", positive([-x for x in c], 593))
    h = [Q("668.4"), -Q("96.1"), 1]
    positive([h[0], h[1] - 95, 1], 593)
    f = test(h)
    print("shifted polynomial in n-593", positive(f, 593))
    verify(shift(f, 592)[0] < 0)
    for n in (592, 593):
        print(n, "signed test", shift(f, n)[0])
    print("593 through 647: arithmetic OK")


if __name__ == "__main__":
    cap()
    local()
    diagonal()
