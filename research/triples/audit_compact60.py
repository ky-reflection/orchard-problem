"""Replay high boundary prices by peeling rows and balancing around a fixed set."""

from functools import cache
from itertools import combinations
from math import comb
from fractions import Fraction

import compact60 as gen
import fan_labels_boxes as alt
from audit_120 import check


def domains(m):
    yield from alt.models(m)
    if m in (22, 24, 26):
        # Mixed lift, with all q up to 2N, reflected in the first axis by
        # reversing the order of the two oval coordinates.
        N = m // 2
        yield (
            "mixed",
            [(q + d, q, -2 * q - d) for q in range(2 * N) for d in range(3, N - 2)],
        )


def replay(m):
    for kind, rows in domains(m):
        if len(rows) < 30:
            continue
        # The extra size-26 price is used by balance65.
        tests = [(54, 3, 78)]
        for n, top in gen.LIMITS.items():
            for size in range(m, top + 1):
                full = kind == "circle" and m == size
                bound = gen.BOUNDS[n][size - 24][full] if size >= 24 else 0
                tests.append((*gen.COLUMNS[gen.PRICE[n]], bound))
        todo = [frozenset(rows)]
        seen = set()
        while todo:
            pts = todo.pop()
            if pts in seen:
                continue
            seen.add(pts)
            total = len(pts)
            if total < 30:
                continue
            widths = []
            for i, col in enumerate(zip(*pts)):
                lo, hi = min(col), max(col)
                widths.append(hi - lo + 1)
                for edge in (lo, hi):
                    if total - col.count(edge) >= 30:
                        todo.append(frozenset(p for p in pts if p[i] != edge))
            j = sum(widths)
            if kind == "mixed":
                N = m // 2
                total = min(total, N * (N - 5) // 2)
            if m == 25:
                unmarked = 24 * total - 54 * (j - 9) - 168
                check(unmarked <= 24)
                if kind == "circle" and unmarked > 12:
                    # After an omission the unmarked amount is already <= 0.
                    deg = alt.degree_five(
                        list(pts), [(min(c), max(c)) for c in zip(*pts)], total, j
                    )
                    check(deg is None or unmarked + 10 * min(6, deg) <= 52)
            # A threshold on the minimum number of marks needed to violate
            # any column. Test distances directly after deleting each candidate.
            for v in range(total, 29, -1):
                need = min(
                    (cap + 168 + p * (j - 9) - 24 * v) // (2 * r) + 1
                    for p, r, cap in tests
                )
                if need > 6:
                    break
                check(kind != "mixed" and 1 <= need <= 6)
                check(
                    all(
                        24 * v + 12 * r - 168 - p * (j - 8) <= cap
                        for p, r, cap in tests
                    )
                )
                for sub in combinations(pts, v):
                    deg = [0] * v
                    for a, b in combinations(range(v), 2):
                        if sum(abs(x - y) for x, y in zip(sub[a], sub[b])) == 2:
                            deg[a] += 1
                            deg[b] += 1
                    check(sum(deg) <= 6 * v - 2 * j)
                    if sum(deg) == 6 * v - 2 * j:
                        check(deg.count(5) < need, m, kind, v, j, need)


def load(n, H):
    q, r = divmod(H, n)
    return (n - r) * comb(q, 2) + r * comb(q + 1, 2)


@cache
def incidence(n, q, H, b, s):
    # Choose one of the full sets. Count loads on it and off it.
    return min(
        load(s, z) + load(n - s, H - s - z) for z in range(9 * (q - 1) - (b - 1) + 1)
    ) + comb(b - 1, 2) <= 9 * comb(q - 1, 2)


def verify(n, expected):
    den, t = gen.side.read(gen.TABLE, gen.COLUMNS)
    i = gen.PRICE[n]
    f = n - 4 - 2 * int(n % 3 == 0)
    goal = 4 * (
        n * (n - 1) - 2 * f - Fraction(f * t["X"][i] + (4 * f - 12) * t["E"][i], den[i])
    )
    for refined, target in enumerate(expected):
        # Build the price frontier by adding one equal-or-smaller set.
        states = {(gen.LIMITS[n], 1, 0, 0): 0}
        best = 0
        for q in range(1, 1 + n * (n - 1) // 180):
            nxt = {}
            for (last, previous, H, b), bill in states.items():
                for s in range(24, last + 1):
                    for isfull, fee in enumerate(gen.BOUNDS[n][s - 24]):
                        if not fee or (last == s and isfull > previous):
                            continue
                        h = H + s
                        count = b + refined * isfull
                        if load(n, h) + comb(count, 2) > 9 * comb(q, 2):
                            continue
                        value = bill + fee
                        key = s, isfull, h, count
                        nxt[key] = max(nxt.get(key, 0), value)
            states = nxt
            best = max(best, max(states.values(), default=0))
        # At a tie put full circles first, as in the extremal load test.
        check(best == target)
        if refined and n == 60:
            check(best == 502 and 488 < goal)
            # Rebuild all possible multiplicities with fee >= goal, without
            # assuming the unique maximizing pattern from the primary code.
            end = 1 + n * (n - 1) // 180
            for a in range(end):
                for b in range(end - a):
                    for c in range(end - a - b):
                        for d in range(end - a - b - c):
                            if 6 * a + 30 * b + 44 * c + 60 * d < goal:
                                continue
                            seq = (
                                [(25, 1)] * d
                                + [(25, 0)] * c
                                + [(24, 1)] * b
                                + [(24, 0)] * a
                            )
                            H = B = 0
                            for j, (s, k) in enumerate(seq, 1):
                                H += s
                                B += k
                                if load(n, H) + comb(B, 2) > 9 * comb(j, 2):
                                    break
                                if B and not incidence(n, j, H, B, 25 if d else 24):
                                    break
                            else:
                                raise ArithmeticError((a, b, c, d))
        else:
            check(best < goal + 320 * (1 - refined))
    print("PASS separate load comparison", n)


if __name__ == "__main__":
    for m in range(12, 27):
        replay(m)
    print("PASS alternate boxes through 26")
    for n, expected in [
        (60, (690, 502)),
        (62, (378, 198)),
        (64, (712, 500)),
        (65, (242, 144)),
    ]:
        verify(n, expected)
