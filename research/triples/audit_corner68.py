"""Replay the 68-point corner inequalities without taking symmetry orbits."""

from collections import Counter
from itertools import product
from math import comb

import polyfan_side_audit as side
from audit_120 import check


def ordinary(w, s, data, valid, refine=None, high=False):
    if not high and "H" in w:
        return
    # Count eligible XX edges from scratch.
    q = s.count("Q")
    data["owe"] = sum(
        (int("H" not in w) if q == 1 else -1)
        for i, t in enumerate(w)
        if t == "X" and (s[i - 1] == "Q") != (s[i] == "Q")
    )
    for i, t in enumerate(s):
        if t != "Q" or w[i] + w[(i + 1) % 4] != "RR":
            continue
        left, mid, right = [s[(i + j) % 4] for j in (1, 2, 3)]
        if q > 1 or w.count("R") < 4 or mid == "F":
            for key in ("+strong", "+allg", "+bend"):
                data[key] -= 1
        elif mid == "G":
            if left == right == "G":
                data["+allg"] += 1
                data["+bend"] += 1
            if (left, right) in (("G", "G"), ("D", "G"), ("G", "D")):
                data["+strong"] += 1
    yield from side.rim_ordinary(w, s, data, valid, refine)


class Audit:
    filename = "corner68.csv"
    columns = [(48, 4), (48, 5)]

    def __init__(self):
        self.ends = set()

    ordinary = staticmethod(ordinary)

    def regular(self, data, w, marks, opposite, fail):
        for i, t in enumerate(w):
            if t == "R" and w[i - 1] == w[(i + 1) % 6] == "G":

                def sidecode(d):
                    return marks[(i + d) % 6] + str(fail(i + 2 * d, i + 3 * d))

                ends = [sidecode(-1), sidecode(1)]
                ray = (i + 3) % 6
                role = "t"
                if w[ray] == "X" and not (fail(ray - 1, ray) or fail(ray, ray + 1)):
                    flags = [opposite[(ray + d) % 6] for d in (1, -1)]
                    if flags.count("0") == 1:
                        role = "a"
                        if flags[0] == "1":
                            ends.reverse()
                if role == "t":
                    ends.sort()
                self.ends.add((role, *ends))
                data["match" + role + "".join(ends)] += 1
            if t != "X":
                continue
            for d in (-1, 1):
                order = [(i + j * d) % 6 for j in range(6)]
                x, b, v, m, u, a = order
                if fail(x, b) or w[b] != "R" or fail(b, v):
                    continue
                if fail(a, x):
                    if w[v] == "R" and fail(v, m):
                        data["+strong"] -= 1
                    continue
                if w[a] != "R" or w[v] != "G" or fail(a, u) or opposite[b] != "0":
                    continue
                if w[u] == "G" and opposite[a] != "1":
                    continue
                good = w[m] == "G" or (w[m] == "R" and marks[v] in ("3", "5"))
                if not good or w[u] in "XH" or fail(u, m):
                    data["+strong"] -= 1
                    if w[u] == "G":
                        data["+allg"] -= 1

    def replay(self, direct):
        valid = direct.good()
        direct.ordinary()
        ends = direct.regular()
        direct.links(ends, valid)
        direct.caps()
        for (a, x, y), (b, p, q) in product(self.ends, repeat=2):
            for u, v, first in ((p, q, x), (q, p, y)):
                if (x[0], u[0]) not in valid or (y[0], v[0]) not in valid:
                    continue
                row = Counter()
                row["match" + a + x + y] -= 1
                row["match" + b + p + q] -= 1
                if a == "a" and u[1] == "1":
                    row["+bend"] -= 1
                if b == "a" and first[1] == "1":
                    row["+bend"] -= 1
                direct.check("bend", row)
        check(direct.COUNT["bend"] > 0)
        direct.check(
            "long",
            Counter(E=3, **{k: -5 for k in ("+xext", "+strong", "+allg", "+bend")}),
        )
        print("PASS corner orientations", self.filename, dict(direct.COUNT))


def totals():
    # Doubled values, independently minimizing over inside loads.
    def balanced(v, n):
        q, r = divmod(v, n)
        return n * comb(q, 2) + r * q

    for m in range(47, 54):
        k = 68 - m
        prices = (
            [0, 12, 30, 51, 72, 96, 132, 156, 192]
            if m == 47
            else [3, 15, 32, 57, 78, 102, 138, 162]
        )
        ceiling = min(k + 9, 20 + len(prices))
        dp = {(ceiling, 0, 0): 0}
        best = 0
        for q in range(1, 61):
            nxt = {}
            for (a, h, b), value in dp.items():
                for t in range(22 if m == 47 else 21, a + 1):
                    z = h + t
                    small = b + int(t == 21)
                    if min(
                        balanced(i, m) + balanced(z - i, k) for i in range(9 * q + 1)
                    ) + comb(small, 2) > 9 * comb(q, 2):
                        continue
                    key = t, z, small
                    nxt[key] = max(nxt.get(key, 0), value + prices[t - 21])
            dp = nxt
            if not dp:
                break
            best = max(best, max(dp.values()))
        check(not dp and best == (192, 171, 162, 138, 102, 78, 57)[m - 47])
        bill = (594, 634, 639, 639, 645, 645, 651)[m - 47] * 2 + best
        if m == 47:
            check(5 * bill < 2 * 3484 and 35 * (597 + 123) < 25236)
        else:
            check(35 * bill < 2 * 25236)
    check(35 * 721 + 1 == 25236)
    print("PASS all seven corner totals")


if __name__ == "__main__":
    side.main(rim=True, corner=Audit())
    totals()
