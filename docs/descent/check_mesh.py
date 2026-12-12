"""Rational checks of row sums and endpoint bounds. No geometric objects."""

from check_moment import Q, verify


def row(b, i):
    # X-Z=i, X+Y+Z=b-12; evaluate a bound on one vertex of the graph.
    A = b - 12
    c = 5 * (b - 11)
    total = 0
    for Z in range((A - i) // 2 + 1):
        X = Z + i
        Y = A - X - Z
        for j, r in ((abs(Y - X), Z), (abs(Y - Z), X)):
            units = (Y > 0) + (r > 0)
            if 8 * max(i, j) >= c:
                total += units * (2 * (i > j) + (i == j)) * c**3
            else:
                total += units * (c**3 + 512 * (i**3 - j**3))
    return Q(total, 2 * c**3)


def circle():
    gaps = [
        (Q(5 * max(60, b) - 56, 8) - row(b, i), b, i)
        for b in range(13, 111)
        for i in range(b - 11)
    ]
    verify(min(gaps)[0] >= 0)
    print(len(gaps), "row bounds; minimum gap,b,i", min(gaps))


def split(a, p):
    N = a - p
    D = p - 4
    k = Q(5 * a - 56, 8)
    co = k - N + 8
    j = Q(p, 3)
    # Lower endpoint, DD hinge, crossover of the two affine bounds.
    vmin = max(0, Q(3, 2) * k - p + 2)
    t = (D * (N - 6) - j * (N - p - 2 + j) - Q(1, 4)) / (D - j)
    verify(D - j > 0 and k > D and co < N and j + 1 <= p // 2)

    def cost(v):
        L = min(D * (N - 6), D * v - j * (v - N + p + 2 - j) + Q(1, 4))
        verify(L >= 0)
        return (
            (L - co * L / N if co > 0 else L - co * p)
            + (v * v - max(0, v - D) ** 2 + 1) / 2
            - k * v
        )

    return max((cost(v), p, v, a) for v in (vmin, Q(D), t) if v >= vmin)


def mixed():
    checks = [split(a, p) for a in range(60, 111) for p in range(10, (a + 1) // 2)]
    verify(max(checks)[0] < 0)
    print(len(checks), "two-coset endpoints; max excess,p,v,a", max(checks))
    for t in range(9, 55):
        a = max(60, 2 * t + 1)
        k = Q(5 * a - 56, 8)
        verify(k >= t + 1)
        s = t - 2
        verify((t - 7) * (t - 8 - k + s) + Q(s * s, 2) - k * s <= 0)
    for N in range(9, 56):
        k = Q(5 * max(60, 2 * N) - 56, 8)
        if N <= 24:
            verify(Q((N - 7) * (3 * N - 8), 2 * N - 7) <= k)
        elif N <= 27:
            verify(Q(3 * N - 23, 2) <= k)
        else:
            verify(Q(5 * N, 4) - 8 <= k)
    for a in range(60, 111):
        k = Q(5 * a - 56, 8)
        w = 3 * k / 2 - 2 * Q(a, 3)
        g = 2 * k + 12 - a
        verify(w > 0 and g > 0 and k >= Q(a, 2) and Q(a, 3) - 4 <= k and a - k <= k)
        verify(w * g >= 2 * Q(a, 3) * (2 * Q(a, 3) - k - 8))
        verify(4 * w * g >= max(0, a - k - 8 - w) ** 2)
    print("small repeated coset, double grid, three cosets OK")


if __name__ == "__main__":
    circle()
    mixed()
