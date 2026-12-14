"""Partial exclusions one step beyond the certified bands. See marks66.md."""

from itertools import combinations_with_replacement
from math import comb

import audit72 as audit
import exclusive68 as ex
import marks66
import middle60
import polyfan_flex_boxes as boxes
from audit_120 import check


def shared(n):
    # Sum zero by translation. Add residues in increasing order, counting
    # triples when their last vertex arrives. need[x] counts earlier pairs
    # with completion x. Count tangent pairs in both directions.
    check(n in (23, 26) and n % 3)
    tangents = [0] * n
    for i in range(1, n):
        y = (-2 * i) % n
        tangents[i] |= 1 << y
        tangents[y] |= 1 << i
    need = [0] * n
    selected = []
    count = peak = 0

    def visit(start, mask, score):
        nonlocal count, peak
        left = 9 - len(selected)
        for i in range(start, n - left + 1):
            gain = score + 3 * need[i] + 2 * (mask & tangents[i]).bit_count()
            if left == 1:
                count += 1
                peak = max(peak, gain)
                continue
            for j in selected:
                need[(-i - j) % n] += 1
            selected.append(i)
            visit(i + 1, mask | (1 << i), gain)
            selected.pop()
            for j in selected:
                need[(-i - j) % n] -= 1

    visit(0, 0, 0)
    check(count == comb(n, 9) and peak < 36, n, count, peak)
    return peak


def high_line(den, table, demand):
    i = 2
    d = den[i]
    x, e, a = (table[k][i] for k in ("X", "E", "A"))
    f = audit.defect(68)
    check(d * demand(68)[5] == 16 * ((68 * 67 - 2 * f) * d - x * f - 4 * (f - 3) * e))
    for r in range(4, 14):
        cap = r * (89 - r) // 2
        pay = (x + 4 * e) * comb(r, 2) + 4 * e * (r - 3) - 2 * r * a - 100 * d
        check(pay > 0)
        for v in range(8, cap + 1):
            j = min(h + (2 * v + h - 1) // h for h in range(2, r - 1))
            check(4 * v * pay >= cap * d * max(0, 24 * v - 50 * (j - 9) - 168))


def proper(a, S):
    # No contributing full single circle. Handle complete pairs separately.
    middle60.dense.verify(68, a, 200, S, 500, a, middle60.chords)
    *_, opts, sizes = boxes.interval_scan(a, proper=True)
    cap = max(S, max(sizes.values()))
    check(cap == audit.labels.capacities(a, a - 1)[-1] and cap < 3 * 19)
    check(3 * boxes.expansion(19) > audit.path.pure(a) // 6)
    pair = audit.path.full(68, a)[audit.labels.PRICES.index(50)]
    check(pair == 0)
    best = 18 if a % 2 == 0 else 0
    for v, j, d, s in opts:
        if d == 0 and j <= 18:
            # Curvature with no degree two, or keep the ear surplus.
            check(j >= 15)
            s = min(s, 4)
        best = max(best, 2 * d + 3 * s - j + 9)
    for (v, j, d, s), (w, k, e, t) in combinations_with_replacement(opts, 2):
        if v + w <= cap:
            best = max(best, 2 * (d + e) + 3 * min(6, s + t) - j - k + 18)
    return best


def primary(charges):
    check(audit.K(68, 46) == 6 * 264 and audit.path.circle(68) == 35)
    check(not any(audit.path.full(68, 46)))
    check(ex.LIMITS[68, 46] == ex.LIMITS[66, 46])
    check(max(M for M, t, g in ex.exceptions(68, 46)) == 540)
    for M in [534, 540]:
        check(ex.cap(46, 35, 195, M, 264) <= M)
    # At 540 the four-mark proof is independent of the exterior size.
    marks66.peak_marks()
    check(charges(68, 46, 6 * 264)[4] == 16 * 519)
    # For lower bills, if the sum of j-9 is small, use isoperimetry.
    fee = [0] * 36
    for j in range(10, 45):
        D = 6 * ((j * j + 3) // 12) - 12 * j + 66
        for w in range(j - 9, 36):
            fee[w] = max(fee[w], fee[w - j + 9] + D)
    check(max(fee) == 504)
    return max(519 + 6, 534 - 36 // 2 + 9, max(fee) + 9)


def verify(demand, charges, exclude, den, table):
    ex.verify(67, 43, 31, demand)
    ex.verify(68, 46, 29, demand)
    check(exclude(68, 46, 28, 21, 0, 264))
    check(exclude(68, 46, 0, 23, 0, 264))
    high_line(den, table, demand)
    p = primary(charges)
    check(p == 525)
    for a, q in [(22, 0), (23, 6), (26, 38), (27, 54)]:
        check(charges(68, a, audit.path.pure(a))[5] == 16 * q)
    check(68 - 46 - 27 + 27 == 22 and 16 * (p + 54) < demand(68)[5])
    check(68 - 46 - 26 + 27 == 23)
    H = 26 + 5 * 23
    check(
        min(
            sum(i // 46 for i in range(z)) + sum(i // 22 for i in range(H - z))
            for z in range(55)
        )
        > 9 * comb(6, 2)
    )
    check(16 * (p + 38 + 4 * 6) < demand(68)[5] + 16 * 100)
    check(proper(26, 49) <= 60 and proper(23, 34) <= 8)
    check(30 + 4 * 6 == 38 + 4 * 4 == 54)
    check(26 + 23 - 22 - 2 * 9 == 9)
    scores = [shared(n) for n in (23, 26)]
    print(
        "PASS partial 68,46: remaining secondary sizes 24,25,30,31. Circle scores",
        scores,
    )
