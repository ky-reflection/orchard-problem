"""Independent directed patterns, coordinate identities and forward budgets."""

from itertools import product
from math import comb

import audit_centres62
import audit_pivots62 as alt
import audit_rays65
import polyfan_side_audit as side
from audit_120 import check


class Audit(audit_rays65.Audit):
    filename = "hinge61.csv"
    columns = [(54, 6), (48, 3), (48, 8)]

    def ordinary(self, w, s, data, valid):
        data["+freeze3"] = -int(s.count("Q") >= 2 and any(
            s[i] == "Q" and s[(i + d) % 4] == s[(i + 2 * d) % 4] == "G"
            for i in range(4) for d in (-1, 1)
        )) if s.count("G") >= 2 else data["+freeze3"]
        yield from super().ordinary(w, s, data, valid)


def cross(a, b):
    return tuple(a[i - 2] * b[i - 1] - b[i - 2] * a[i - 1] for i in range(3))


def identities():
    # Polynomial identities, individual degree at most six. No divisions.
    for x, y, d, k in product(range(7), repeat=4):
        z = d + y
        R, M = (0, -1, x), (-1, -1, z)
        N = cross(cross(R, M), (y, -1, 1))
        other = (-1 - d, 0, y)
        p = (-d * (1 + k), y + 1 - d * k, y + 1 - d * k)
        A, B, C = cross(N, other)
        ref = z + 1 + x * y
        check(sum(i * j for i, j in zip(p, (A, B, C))) == d * y * (x * (1 + d) * k - ref))
        H = d * ref - x * (1 + d)
        check(B == -H)
        t = x - z - 1
        check(x * (A + C) - H * t == ref * (d * (z + 1) - x * (d + 1)))
        check(t * d * y * (d + 1) + ref * y * d - (d + 1) * (
            x * (d + 1) * (y + 1) - d * ref) == (x - d) * (z + 1) * (d * y - d - 1))
    print("PASS coordinate identities on an interpolation grid")


def forward():
    states = {(0, 0, 0, 0): 0}
    for i in reversed(range(9)):
        a = i + 24
        for heavy, price in enumerate((audit_centres62.LIGHT[i], audit_centres62.HEAVY[i])):
            for (q, h, count, big), cost in list(states.items()):
                if heavy and (big >= 31 or (big >= 29 and a >= 27)):
                    continue
                for r in range(1, 21 - q):
                    if heavy and r >= 2 and a >= 29:
                        break
                    b = count + r * heavy * (a != 30)
                    u, v = divmod(h + r * a, 61)
                    if 61 * comb(u, 2) + u * v + comb(b, 2) > 9 * comb(q + r, 2):
                        break
                    key = q + r, h + r * a, b, max(big, a * heavy)
                    states[key] = max(states.get(key, 0), cost + r * price)
    check(max(states.values()) == 474)
    for kind, t, data in alt.domains(38):
        for box, width in alt.outer64.corners(data, 90):
            check(12 * len(box) + 195 - 27 * width <= 474)
    for v in range(30, 90):
        check(12 * v + 195 - 27 * (alt.isqrt(12 * v - 4) + 1) <= 474)
    check(alt.one(38, 28) == 108)
    for a in range(29, 34):
        raw = 0
        for k in range(a - 24, 10):
            limit = 62 * 61 + 58 - 3 * 38 * 24 + k * (3 * a - 2 * k - 1)
            for (u, d, p), (v, e, q) in product(alt.joint.budgets(62, 38), alt.joint.budgets(62, a)):
                if 6 * (u + v) > limit:
                    continue
                if a == 33 and 2 * (d + e) > 29 * 37 + 24 * 32 + 58 - 29 * 24:
                    continue
                raw = max(raw, p + q)
        check(raw == (336, 348, 366, 390, 396)[a - 29])
        check(alt.tail(38, a) == (54 if a == 29 else 0))
    print("PASS alternate packing at 61 and 62")


if __name__ == "__main__":
    identities()
    side.main(rim=True, corner=Audit())
    forward()
