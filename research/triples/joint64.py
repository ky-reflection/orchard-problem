"""Exclusive prices with two mark rates at n=64. See joint64.md."""

from fractions import Fraction as F
from itertools import combinations

import audit72 as audit
import balance65
import exclusive68 as ex
import population67 as pop
from audit_120 import check

# Unmarked primary, largest secondary in the first test, secondary cap.
ROWS = {42: (390, 29, F(207, 2)), 43: (426, 28, F(153, 2))}
JOINT = {(42, 30): 492, (42, 31): 504, (43, 29): 498, (43, 30): 510}


def peak():
    # Only an actual 426-piece can lift this primary above 420.
    check(ex.cap(43, 33, 190, 420, 230) <= 420)
    check({(kind, label) for kind, label, cost, _, _ in ex.models(43, 420)} == {
        ("rank", 62), ("rank", 63), ("rank", 64),
        ("split", (24, 19)), ("split", (25, 18)), ("split", (26, 17)),
    })
    for t in (62, 63, 64):
        for z in range(2, 41):
            for e in range(3, 40):
                if abs(3 * z - t) <= 3 and abs(z - e) >= 3:
                    check(0 < abs(z + 2 * e - t) < 43)
    for N in range(24, 27):
        x = 43 - N
        if 3 * (x - 3) == 2 * N:
            for j in (1, x - 2):
                along = sum((sum(row) - 3 * j) % N == 0 for row in combinations(range(x), 3))
                check(along + x * ((N - 2) // 2) > 230)
        else:
            check(3 * (x - 3) < 2 * N)
    # A 420-piece limit permits at most 420 for any nonpeak row.
    check(all(v <= 426 for v, _, _ in ex.exceptions(64, 43)))
    check(all(v <= 420 for v, t, _ in ex.exceptions(64, 43) if t < 212))


def final_pair():
    n, m, a = 64, 43, 30
    U = audit.K(n, m) + 27 * (a - 9) + 72
    E = 34 * 42 + 21 * 29 + 60 - 34 * 21
    high = {
        (p, q)
        for u, d, p in ex.offers(n, m)
        for w, e, q in ex.offers(n, a)
        if 6 * (u + w) <= U and 2 * (d + e) <= E and p + q > 504
    }
    check(high == {(426, 84)})
    # When 426 is only an upper bound on a nonpeak primary, replace
    # it by 420. The secondary bound of 84 remains valid.
    return max(504 + 30, 420 + 84 + 30, 426 + 84 + 25)


def verify(charges):
    n = 64
    lower = {r: pop.demand(n, *balance65.prices()[48, r]) for r in (3, 5)}
    check(lower == {3: F(998964, 1951), 5: F(190481, 356)})
    peak()
    for m, (unmarked, last, price) in ROWS.items():
        check(max(b for _, _, b in ex.offers(n, m)) == unmarked)
        check(pop.secondary(n, m, 48, 3, charges, last) == price)
        amount = unmarked + 9 + price
        check(amount < lower[3])
        print("PASS first rate", n, m, amount, "gap", lower[3] - amount)
        for a in range(last + 1, n - m + 10):
            check(n - m - a + 27 <= 19)
            raw = ex.bound(n, m, a)
            check(raw == JOINT[m, a])
            total = final_pair() if (m, a) == (43, 30) else raw + 30
            check(total < lower[5])
            print("PASS joint", n, m, a, raw, total, "gap", lower[5] - total)


if __name__ == "__main__":
    from frontier60 import charges

    verify(charges)
