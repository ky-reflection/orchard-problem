"""Alternate mark windows, nominal budgets and balanced tails at 62."""

from functools import cache
from itertools import combinations, product
from math import comb, isqrt

import audit72
import audit_exclusive68 as joint
import fan_labels_boxes as alt
import outer64
from audit_120 import check


def domains(m):
    for t in range(12, (3 * m - 3) // 2 + 1):
        cells = {}
        for a, b in combinations(range(1, m - 1), 2):
            c = t - a - b
            if b - a >= 3 and c - b >= 3 and c < m - 1:
                cells[a, b, c] = [z for z, d in ((a, c - b), (c, b - a)) if d == 4]
        yield "path", t, cells
    for x in range(4, m // 2 + 1):
        n = m - x
        for t in range(2):
            cells = {}
            for i in range(1, x - 1):
                for d in range(3, n - 2):
                    if (i - d) % 2 == t:
                        u = (d - i - t) // 2
                        cells[i, -i - u, u] = [i] if d in (4, n - 4) else []
            yield "split", x, cells
    for kind, pts in alt.models(m):
        if kind in ("repeat", "separate"):
            yield kind, 0, dict.fromkeys(pts, [])


@cache
def order_allowed(m, t, h):
    if h % 2:
        return True
    n = h // 2
    if n <= m:
        return False
    count = sum(b < (t - a - b) % n < m for a, b in combinations(range(m), 2))
    return 6 * count <= min(audit72.K(62, m), audit72.path.pure(m))


@cache
def marks(m, kind, t, pivots):
    if kind == "path":
        # Twice the circumference, sampled on and between all breakpoints.
        best = 0
        for h in range(2 * (m - 1) + 1, 6 * m + 11):
            if not order_allowed(m, t, h):
                continue
            check(all(abs(6 * z - 2 * t) + 6 < 2 * h for z in pivots))
            best = max(best, sum(min(2, sum(abs(6 * z - 2 * t - offset) <= 6
                                             for z in pivots)) for offset in (-h, 0, h)))
        return best
    check(kind == "split")
    # In sixths of a step the flexes are 2n apart. Endpoints of the
    # tested pivot windows have even residues. Odd ones sample open gaps.
    n = m - t
    best = 0
    for phase in range(2 * n):
        s = 0
        for f in range(phase, 6 * n, 2 * n):
            here = [z for z in pivots if abs(6 * z - f) <= 6]
            s += min(2, max(int(bool(here)), sum(6 * z != f for z in here)))
        best = max(best, s)
    return best


def shapes(targets=((26, 36), (34, 276), (35, 309), (36, 357))):
    for m, target in targets:
        for kind, t, data in domains(m):
            first = next((v for v in range(30, len(data) + 1)
                          if 12 * v - 27 * (isqrt(12 * v - 4) + 1) + 195 > target), None)
            if first is None:
                continue
            for box, j in outer64.corners(data, first):
                w = 12 * len(box) - 27 * j + 159
                if w + 36 <= target:
                    continue
                check(w + 36 - 24 <= target)
                graph = {a: {b for b in box if sum(abs(i - k) for i, k in zip(a, b)) == 2}
                         for a in box}
                for drop in (None, *box):
                    if w - 12 * (drop is not None) + 36 <= target:
                        break
                    sub = {p: len(g) - int(drop in g) for p, g in graph.items() if p != drop}
                    if sum(len(set(c)) for c in zip(*sub)) != j:
                        continue
                    if 6 * len(sub) - sum(sub.values()) != 2 * j:
                        continue
                    bill = 12 * len(sub) - 27 * j + 159
                    five = [p for p, d in sub.items() if d == 5]
                    if bill + 6 * min(len(five), 6) <= target:
                        continue
                    pivots = tuple(sorted({z for p in five for z in data[p]}))
                    if kind == "path":
                        check(len({z for p in sub for z in p}) == m - 2)
                    else:
                        check(kind == "split" and len({p[0] for p in sub}) == t - 2)
                    check(bill + 6 * marks(m, kind, t, pivots) <= target, m, kind, t, pivots)
        print("PASS flex breakpoints", m)


def tail(m, a):
    # For a fixed load on the common points, fill the three other
    # groups by the least marginal cost with its capacity respected.
    best = 0
    for k in range(m + a - 62, 10):
        z = 62 - m - a + k

        @cache
        def prefix(q, H):
            for both in range(k * q + 1):
                other = 9 * q - both
                marginal = sorted([i // (m - k) for i in range(other)] +
                                  [i // (a - k) for i in range(other)] +
                                  [i // z for i in range(z * q)])
                count = H - both
                if 0 <= count <= len(marginal):
                    price = sum(i // k for i in range(both)) + sum(marginal[:count])
                    if price <= 9 * comb(q, 2):
                        return True
            return False

        active = {(0, 0)}
        for q in range(1, 14):
            active = {(s + v, c + fee) for s, c in active for v, fee in ((22, 9), (23, 24))
                      if prefix(q, s + v)}
            if not active:
                break
            best = max(best, max(c for _, c in active))
        check(not active)
    return best


def one(m, top=None):
    if top is None:
        top = 65 - m
    prices = [(24, 6, 18), (25, 24, 30), (26, 36, 48), (27, 60, 90),
              (28, 84, 96), (29, 114, 132), (30, 141, 162), (31, 174, 204)]
    order = sorted(((v, size, f) for size, lo, hi in prices if size <= top
                    for f, v in enumerate((lo, hi))), reverse=True)
    states = {(0, 0, 0, 0): 0}
    for value, size, heavy in order:
        for (q, s, b, big), cost in list(states.items()):
            for i in range(1, 22 - q):
                h = s + i * size
                w = q + i
                B = b + i * heavy * (size != 30)
                L = big + i * heavy * (size >= 30)
                if L > 1:
                    break
                marginal = [j // m for j in range(9 * w)]
                marginal.extend(j // (62 - m) for j in range(h))
                if sum(sorted(marginal)[:h]) + comb(B, 2) > 9 * comb(w, 2):
                    break
                k = w, h, B, L
                states[k] = max(states.get(k, 0), cost + i * value)
    return max(states.values())


def sums():
    for m, primary, end in ((34, 276, 240), (35, 309, 210), (36, 357, 162)):
        rest = one(m)
        check(rest == end and 448 * (primary + rest) < 233713)
        for a in range(66 - m, min(m, 71 - m) + 1):
            extra = tail(m, a)
            raw = 0
            for k in range(m + a - 62, 10):
                x, y = m - k, a - k
                limit = 62 * 61 + 58 - 3 * m * (62 - m) + 3 * k * y + k * (k - 1)
                for (u, d, p), (v, e, q) in product(joint.budgets(62, m), joint.budgets(62, a)):
                    if 6 * (u + v) > limit:
                        continue
                    if m + a == 71 and x * y + 2 * (d + e) > x * (m - 1) + y * (a - 1) + 58:
                        continue
                    raw = max(raw, p + q)
            check(raw > 0)
            if 1951 * (2 * raw + 36 + extra) >= 2 * 752616:
                check(89 - m - a <= 20 and 10680 * (raw + 30) < 4357693)
            print("PASS unreduced two-curve count", m, a, raw, extra)


if __name__ == "__main__":
    shapes()
    sums()
