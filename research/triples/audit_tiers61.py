"""Replay degree thresholds, circle overlaps and the joint bound at 39."""

from itertools import product, combinations
from math import comb

import audit_pivots62 as alt
import audit_rates61
import audit_slope61
from audit_120 import check


def prices(m, p, kind, t):
    if m == 38:
        return 532 if p == 52 else 530
    if m == 31:
        if kind == "path":
            return 2 * {42: 97, 43: 104, 44: 104, 45: 104}.get(t, 88)
        return 2 * {11: 97, 12: 104, 13: 104, 14: 97}.get(t, 88)
    if p == 54:
        return (
            537
            if (kind == "path" and t >= 55 or kind == "split" and t >= 16 and t <= 18)
            else 530
        )
    if kind == "path":
        return 2 * (266 if t <= 51 else 269 if t <= 53 else 276)
    return 2 * {14: 269, 15: 276, 16: 285, 17: 285, 18: 276, 19: 269}.get(t, 266)


def windows():
    for m in (31, 38, 39):
        for p in (52,) if m == 31 else (52, 54):
            audit_slope61.windows(
                m,
                slope=5 * p,
                unit=120,
                target=lambda k, t: 10 * prices(m, p, k, t),
                minimum=45 if m == 31 else 85,
            )
    for d, cap in enumerate((285, 276, 269, 266, 256, 247)):
        lower = (386, 381, 371, 329, 299, 0)[d]
        upper = (213, 218, 228, 270, 300, 599)[d]
        check(lower + upper > 598)
        check(cap + (88, 97, 104, 107, 115, 126)[d] <= 373)


def joined():
    profile = audit_rates61.profile()

    def cost(u):
        return 480 + 20 * u - 13 * (42 + 2 * u - profile[u // 6])

    for a, expected in enumerate((7374, 7241, 7468), 28):
        best = 0
        for i in range(a - 22, 10):
            x, y, z = 39 - i, a - i, 22 - a + i
            limit = 61 * 60 + 57 - 3 * 39 * 22 + 3 * i * y + i * (i - 1)
            budget = 38 * x + (a - 1) * y + 57 - x * y + y * z
            for (u, d, p), (v, e, q) in product(
                alt.joint.budgets(61, 39), alt.joint.budgets(61, a)
            ):
                if a > 28 and v < 117:
                    continue
                if 6 * (u + v) <= limit and 2 * (d + e) <= budget:
                    best = max(best, cost(p) + cost(q))
        check(best == expected, a, best)
        print("PASS joint enumeration", a, best)


def nines(n, t):
    out = {}
    for seq in combinations(range(n - 1), 8):
        z = (3 * t - sum(seq)) % n
        if z <= seq[-1]:
            continue
        row = seq + (z,)
        b = sum((t - 2 * i) % n in row and (3 * i - t) % n != 0 for i in row)
        hits = sum((t - i - j) % n in row for i, j in combinations(row, 2))
        out[hits - b] = max(out.get(hits - b, 0), b)
    return out


def pack(n=61, primary=39, top=27):
    short = nines(22, 0)
    for t in (0, 1):
        big = nines(27, t)
        check(all(h + short[h] + big[h] < 36 for h in short.keys() & big.keys()))
    fees = [
        (27, 75, 0),
        (26, 66, 1),
        (26, 57, 0),
        (25, 54, 1),
        (25, 42, 0),
        (24, 36, 1),
        (24, 24, 0),
        (23, 24, 1),
        (23, 10, 0),
        (22, 6, 1),
    ]
    best = 0
    states = {(0, 0, 0, 0): 0}
    for m, fee, heavy in fees:
        if m > top:
            continue
        for (q, h, b, z), cost in list(states.items()):
            for i in range(1, (29 if n == 61 else 30) - q):
                s = q + i
                v = h + m * i
                marginal = [k // primary for k in range(9 * s)] + [
                    k // (n - primary) for k in range(v)
                ]
                used = sum(sorted(marginal)[:v])
                f = b + i * heavy
                g = z + i * (m == 22)
                if used + comb(f, 2) - comb(g, 2) > 9 * comb(s, 2):
                    break
                key = s, v, f, g
                states[key] = max(states.get(key, 0), cost + i * fee)
                best = max(best, states[key])
    check(best == (117 if n == 61 else 72))
    print("PASS secondary costs", best)


if __name__ == "__main__":
    windows()
    joined()
    pack()
