"""Price an exceptional pair as the two largest profitable classes."""

from functools import cache
from itertools import combinations

import fan_labels_dense_audit as dense
from audit_120 import check


@cache
def sites(x, y, a, t):
    if a in (2, 3):
        return sites(y, x, 3 - a, t)
    return tuple(
        (i, j, t - i - j)
        for i, j in combinations(range(1, x - 1), 2)
        if j - i >= 3 and (j + 3 if not a else 1) <= t - i - j <= (y if a else x) - 2
    )


def no_mixed(n, m, x, y, t):
    """Two paths carrying the proposed AAB sum t, with at most one spare."""
    u = x + y
    check(u <= m <= u + 1 and x >= y >= 4)
    used = dense.completions(x, y)[1]
    for b, j in used:
        if b == 0:
            check(dense.impossible(n, m, x, y, b, j, 1, t), x, y, t, b, j)
        elif b > 1:
            check(dense.impossible(n, m, x, y, 1, t, b, j), x, y, t, b, j)
    # Now only AAB sums remain. A period longer than the whole
    # sum range represents the infinite-order case too.
    f = n - 4 - 2 * (n % 3 == 0)
    parity = int(n % 2 == 0)
    for h in range(x + int(u == m), 2 * x + y + 1):
        rows = [v for (b, j), v in used.items() if b == 1 and (t - j) % h == 0]
        need = sum(max(parity, 2 * u - n - 1 - sum(col)) for col in zip(*rows))
        need += (n - u) * parity
        if h == x:
            # The single additional smooth point interrupts the closing
            # gap of the full oval grid and completes no selected pair.
            need += max(0, 2 * u - n + 1 - parity)
        check(need > 2 * f, x, y, t, h, need)


class Profile:
    def __init__(self, n, m, one, budget, limit, target):
        self.n, self.m = n, m
        self.limit, self.target = limit, target
        self.j = [0] * 8 + [
            next(j for j, c in enumerate(one, 6) if c >= x)
            for x in range(8, one[-1] + 1)
        ]
        check(all(6 * i - 12 * self.j[i] + 66 <= 0 for i in range(8, 24)))
        self.budget = budget
        self.count = self.rejected = self.two = 0

    def path_prices(self, length, omit_sums):
        padded = {(70, 54): 53, (70, 55): 53, (71, 56): 55}.get(
            (self.n, self.m), self.m
        )
        check(length <= padded)
        dense.path_prices(padded, self.limit, length, omit_sums)
        for u in range(padded + 1, self.m + 1):
            for x in range(8, u - 3):
                y = u - x
                for t in dense.windows(x, y):
                    if not dense.priced(sites(x, y, 1, t), self.limit):
                        no_mixed(self.n, self.m, x, y, t)
                        self.rejected += 1

    @cache
    def fee(self, v, limit):
        if v == 0:
            return 0
        return min(
            (
                self.fee(v - w, limit) + max(12 * self.j[w] - 66, 6 * w - limit)
                for w in range(8, v + 1)
            ),
            default=10**7,
        )

    @cache
    def best(self, v, room, once):
        if v < 24 or room < 44:
            return 0
        amount = self.best(v - 1, room, once)
        weight = v + self.j[v] + 3
        if weight <= room:
            more = 0 if once else self.best(v, room - weight, False)
            amount = max(amount, 6 * v - self.fee(v, self.limit) + more)
        return amount

    @cache
    def score(self, v, w, limit, once=False):
        if v < 24:
            return 0
        room = self.budget - v - self.j[v] - 3
        z = self.score(v - 1, w, limit, once)
        if room >= 0:
            z = max(z, 6 * v - self.fee(v, limit) + self.best(min(v, w), room, once))
        return z

    def fits(self, v, w, models, once=False):
        if self.score(v, w, self.limit, once) <= self.target:
            return True
        # Largest multiple of six affordable for the first class.
        lo, hi = 0, self.limit // 6
        while hi - lo > 1:
            mid = (hi + lo) // 2
            if self.score(v, w, 6 * mid, once) <= self.target:
                lo = mid
            else:
                hi = mid
        return lo > 11 and all(dense.priced(row, 6 * lo) for row in models)

    def paths(self, x, y, a, i, b, j, v, w):
        self.count += 1
        if min(v, w) < 24:
            return
        left, right = sites(x, y, a, i), sites(x, y, b, j)
        check(len(left) == v and len(right) == w)
        for u, z, model in ((v, w, left), (w, v, right)):
            if self.fits(u, z, [model]):
                continue
            check(x + y == self.m and a == 1 and b == 3)
            # Other steps have only the endpoints. For this step, rule
            # out every third profitable class by its determinant.
            H = dense.lower_order(self.n, self.m, self.m)
            for p in range(4):
                for t in range(3 * max(x, y)):
                    if (p, t) in ((a, i), (b, j)):
                        continue
                    det = 2 * (t - i) + (p - a) * (i - j)
                    if det == 0 and p % 2 == 0 and -2 * y < i - j < 2 * x:
                        # An odd multiple of the order-two difference
                        # forces it to vanish, making the paths overlap.
                        continue
                    if det == 0 or abs(det) >= H:
                        check(len(sites(x, y, p, t)) < 24, x, y, p, t, det)
            check(self.fits(u, z, [model], True), x, y, i, j, u, z)
            self.two += 1

    def split(self, N, x, v, w):
        self.count += 1
        if min(v, w) < 24:
            return
        models = [
            tuple(
                (i - a, i, i + a)
                for i in range(1, x - 1)
                for a in range(3, N - 2)
                if (i - a) % 2 == parity
            )
            for parity in (0, 1)
        ]
        check(self.fits(v, w, models) and self.score(w, v, self.limit) <= self.target)
