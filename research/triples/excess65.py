"""At most one extra three-point line at 60..65. See euler65.md."""

from fractions import Fraction as F

import audit72 as audit
import balance65
import crown61
import euler65
import fan_labels_dense_audit as dense
import polyfan_side as side
import population67 as pop
import selection63 as sel
from audit_120 import check
from pair_profile import sites

# Start, last scalar test, last ordinary budget, final size, selection.
BANDS = {
    60: (38, 37, 44, 48, 44),
    61: (27, 41, 44, 49, 45),
    62: (27, 43, 45, 49, 46),
    64: (42, 41, 47, 50, 47),
    65: (45, 44, 49, 52, 48),
}
# Class, pair cutoff, piece, whole unmarked price, excluded sums.
CAPS = {
    60: [
        (162, 162, 426, 426, 0),
        (162, 162, 450, 450, 0),
        (172, 172, 480, 480, 0),
        (172, 172, 516, 516, 0),
    ],
    61: [
        (171, 171, 462, 462, 0),
        (171, 171, 462, 462, 0),
        (171, 171, 480, 480, 0),
        (172, 172, 504, 504, 10),
        (181, 181, 504, 510, 52),
    ],
    62: [
        (181, 181, 504, 504, 0),
        (181, 181, 504, 504, 0),
        (181, 181, 504, 504, 10),
        (181, 181, 504, 504, 52),
    ],
    64: [
        (190, 190, 540, 540, 0),
        (190, 190, 552, 552, 0),
        (190, 190, 588, 588, 0),
    ],
    65: [
        (200, 207, 588, 606, 0),
        (200, 207, 630, 630, 0),
        (207, 213, 666, 666, 0),
    ],
}


def periods(n, m, x, y, t, f):
    """Partition by the remaining multiplicities after fixing an AAB sum."""
    u = x + y
    check(24 <= u <= m <= u + 1 and x >= y >= 4)
    parity = int(n % 2 == 0)
    H = dense.lower_order(n, m, u)
    table = dense.completions(x, y)[1]

    def check_keys(keys, extra=0):
        paired = zip(*(table[key] for key in keys), strict=True)
        need = sum(max(parity, 2 * u - n - 1 - sum(col)) for col in paired)
        check(need + (n - u) * parity + extra > 2 * f, n, m, x, y, t, keys, need)

    def match(residues, start, shift=None):
        # A period above all differences also tests infinite order.
        stop = max(start, max(map(abs, residues.values())) + 1)
        for h in range(start, stop + 1):
            if shift is not None and (shift % h < x or (-shift) % h < y):
                continue
            check_keys([key for key, z in residues.items() if z % h == 0])

    # AAA or ABB. The second origin is a translate along the step.
    for shift in {(t - j) * (b - 1) for b, j in table if b in (0, 2)}:
        if -y < shift < x:
            continue
        match({(b, j): j - t + (b - 1) * shift for b, j in table}, H, shift)
    # AAB and BBB only. The step has index at most two.
    for kind, i in table:
        if kind == 3:
            match(
                {(b, j): j - (t if b == 1 else i) for b, j in table if b % 2},
                max(x, (H + 1) // 2),
            )
    # AAB alone. At order x a spare must interrupt the closing gap.
    for h in range(x + int(u == m), 2 * x + y + 1):
        keys = [(b, j) for b, j in table if b == 1 and (t - j) % h == 0]
        extra = max(0, 2 * u - n + 1 - parity) if h == x else 0
        check_keys(keys, extra)


class Full(sel.Prices):
    pad = 52


class Narrow(sel.Prices):
    def path_prices(self, length, omit_sums):
        check(not omit_sums and length < 48 and 48 <= self.m <= 49)
        dense.path_prices(47, self.limit, length)
        f = audit.defect(self.n) - 3 * (self.n == 61 and self.limit == 504)
        for u in range(48, self.m + 1):
            for x in range(8, u - 3):
                y = u - x
                for t in dense.windows(x, y):
                    if not dense.priced(sites(x, y, 1, t), self.limit):
                        periods(self.n, self.m, x, y, t, f)
                        self.rejected += 1


def primary(n, m, charges):
    # Includes the first nine mark units.
    _, _, last, end, s = BANDS[n]
    check(len(CAPS[n]) == end - last)
    if m <= last:
        return F(charges(n, m, audit.K(n, m))[1], 16)
    row = CAPS[n][m - last - 1]
    print("PASS selection", n, m, s, sel.segments(n, m, s), sel.split(n, m, s, grid=True))
    return sel.primary(n, m, s, row, Narrow if row[-1] else Full, grid=True) + 9


def skip(n, p, r):
    x, e, _ = euler65.verify()[p, r]
    check(2 + x + 4 * e > 0)
    return pop.demand(n, x, e) + 3 * (2 + x + 4 * e)


def joint(n, original):
    lower = list(original(n))
    for p in (48, 54):
        i = side.COLUMNS.index((p, 3))
        amount = euler65.demand(n, p)
        check(amount < skip(n, p, 3))
        lower[i] = max(lower[i], 16 * amount)
    return tuple(lower)


def size27(charges):
    n, p = 62, 54
    i = side.COLUMNS.index((p, 3))
    balance65.boxes26()
    rates = [charges(n, a, audit.path.pure(a))[i] for a in range(22, 28)]
    check(rates[:4] == [0, 0, 72, 144] and rates[-1] == 576)
    total = balance65.prefixes(n, (9, 18, 39, 72))
    lower = pop.demand(n, *balance65.prices()[p, 3])
    check(total == 207 < lower == F(3604149, 17377))
    print("PASS size 27 at 62", total, "gap", lower - total)


def verify(cover, charges, original):
    high = crown61.verify()
    for n, (start, scalar, last, end, s) in BANDS.items():
        lower = joint(n, original)
        for m in range(start, scalar + 1):
            print("PASS excess and high lines", n, m, balance65.scalar(n, m, lower, cover))
        for m in range(scalar + 1, end + 1):
            r = 5 if n in (61, 62) else 3
            bill = primary(n, m, charges) + 3 * (r - 3)
            if n - m + 9 >= (21 if r == 5 else 22):
                bill += pop.secondary(n, m, 48, r, charges, common_nine=True)
            bound = skip(n, 48, r)
            check(bill < bound, n, m, bill, bound)
            print("PASS at most one extra", n, m, bill, "gap", bound - bill)
            if m in crown61.REMAINING.get(n, ()):
                if n == 61 and m >= 48:
                    # Restore all 57 defects for the high-line comparison.
                    row = (181, 181, 516, 516, 33 if m == 49 else 0)
                    bill = sel.primary(n, m, s, row, Narrow, grid=True) + 15
                    bill += pop.secondary(n, m, 48, 5, charges, common_nine=True)
                check(bill < high[n], n, m, bill, high[n])
                print("PASS high lines", n, m, "bill", bill, "gap", high[n] - bill)
                continue
            check(bill < euler65.demand(n, 48, r))
            print("PASS high lines", n, m, "gap", euler65.demand(n, 48, r) - bill)
    size27(charges)


if __name__ == "__main__":
    import frontier60

    verify(frontier60.cover, frontier60.charges, frontier60.demand)
