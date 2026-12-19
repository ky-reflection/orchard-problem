"""The 45-point primary at n=65. See peak65.md."""

import audit72 as audit
import balance65
import exclusive68 as ex
import population67 as pop
from audit_120 import check


def peak():
    n, m = 65, 45
    check(audit.path.circle(n) == 34)
    U = audit.K(n, m) // 6
    check(U == 253 and not any(audit.path.full(n, m)))
    check(ex.LIMITS[n, m] == (462, 180))
    check(max(M for M, _, _ in ex.exceptions(n, m)) == 504)
    check([ex.cap(m, 34, 180, M, U) for M in (498, 504)] == [498, 504])
    check(
        {(kind, label) for kind, label, M, *_ in ex.models(m, 498)}
        == {("rank", 66), ("split", (26, 19))}
    )
    # The flex at 22 cannot receive a mark in the first model.
    for z in range(21, 24):
        for e in range(3, m - 3):
            if abs(z - e) >= 3:
                check(0 < abs(z + 2 * e - 66) < m)
    # The second model has pseudoline pivots in [2,16].
    check(3 * (19 - 3) < 2 * 26)


def verify(charges):
    n, m, a = 65, 45, 29
    peak()
    demand = pop.demand(n, *balance65.prices()[48, 5])
    # The no-high conclusion of excess65 is used before this packing.
    rest = pop.secondary(n, m, 48, 5, charges, a - 1)
    ordinary = max(498 + 15, 504 + 10) + rest
    check(rest == 84 and ordinary == 598 < demand)
    check(n - m - a + 27 == 18 and m + a == n + 9)
    check(audit.K(n, m) + 27 * (a - 9) + 72 == 2133)
    check(ex.bound(n, m, a) == 576)
    peaks = {
        (p, q)
        for u, d, p in ex.offers(n, m)
        for w, e, q in ex.offers(n, a)
        if 6 * (u + w) <= 2133 and 2 * (d + e) <= 1485 and p + q == 576
    }
    check(peaks == {(504, 72)})
    bill = max(570 + 30, 576 + 25)
    check(bill == 601 < demand)
    print("PASS marks at 65,45", ordinary, bill, "gap", demand - bill)


if __name__ == "__main__":
    import frontier60

    verify(frontier60.charges)
