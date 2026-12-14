"""Small secondaries at (68,46). See marks66.md and double68.md."""

from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb

import audit72 as audit
import exclusive68 as ex
import marks66
import middle60
import polyfan_flex_boxes as boxes
from audit_120 import check


def shared(n, residue=0, size=9, threshold=36):
    # Add residues in increasing order. need[x] counts earlier pairs
    # with completion x. Count tangent pairs in both directions.
    tangents = [0] * n
    for i in range(n):
        y = (residue - 2 * i) % n
        if y != i:
            tangents[i] |= 1 << y
            tangents[y] |= 1 << i
    need = [0] * n
    selected = []
    count = peak = 0
    ties = []

    def visit(start, mask, score):
        nonlocal count, peak
        left = size - len(selected)
        for i in range(start, n - left + 1):
            gain = score + 3 * need[i] + 2 * (mask & tangents[i]).bit_count()
            if left == 1:
                count += 1
                peak = max(peak, gain)
                if gain >= threshold:
                    ties.append((*selected, i))
                continue
            for j in selected:
                need[(residue - i - j) % n] += 1
            selected.append(i)
            visit(i + 1, mask | (1 << i), gain)
            selected.pop()
            for j in selected:
                need[(residue - i - j) % n] -= 1

    visit(0, 0, 0)
    check(count == comb(n, size) and peak <= (45 if n == 27 else 36), n, count, peak)
    return peak, ties


def circle_graph(row):
    # The equality cases all have sum 1 modulo 24.
    lines = {frozenset(t) for t in combinations(row, 3) if sum(t) % 24 == 1}
    tangent = {frozenset((x, (1 - 2 * x) % 24)) for x in row if (1 - 2 * x) % 24 in row}
    check(len(lines) == 6 and len(tangent) == 9)
    degree = {x: sum(x in t for t in lines) for x in row}
    return lines, tangent, degree


def compatible(left, right):
    A, B, d = left
    C, D, e = right
    if sorted(d.values()) != sorted(e.values()):
        return False
    order = sorted(d, key=lambda x: list(d.values()).count(d[x]))
    image = {}

    def visit():
        if len(image) == len(d):
            return True
        x = order[len(image)]
        for y in e:
            if d[x] != e[y] or y in image.values():
                continue
            # Tangent pairs must be disjoint, and all triples must agree.
            if any(
                frozenset((x, u)) in B and frozenset((y, v)) in D
                for u, v in image.items()
            ):
                continue
            if any(
                (frozenset((x, u, v)) in A) != (frozenset((y, image[u], image[v])) in C)
                for u, v in combinations(image, 2)
            ):
                continue
            image[x] = y
            if visit():
                return True
            del image[x]
        return False

    return visit()


@cache
def circles():
    peaks = []
    for n, r in [(23, 0), (24, 0), (24, 1), (25, 0), (26, 0)]:
        peak, rows = shared(n, r)
        peaks.append(peak)
        if rows:
            check((n, r) == (24, 1))
            graphs = [circle_graph(v) for v in rows]
            for a, b in combinations_with_replacement(graphs, 2):
                check(not compatible(a, b))
            print("PASS nine-point equality cases", len(rows))
    print("PASS circle scores", peaks)


def high_line(den, table, demand, n=68):
    i = 2
    d = den[i]
    x, e, a = (table[k][i] for k in ("X", "E", "A"))
    f = audit.defect(n)
    check(
        d * demand(n)[5] == 16 * ((n * (n - 1) - 2 * f) * d - x * f - 4 * (f - 3) * e)
    )
    for r in range(4, 14):
        cap = r * (89 - r) // 2
        pay = (x + 4 * e) * comb(r, 2) + 4 * e * (r - 3) - 2 * r * a - 100 * d
        check(pay > 0)
        for v in range(8, cap + 1):
            j = min(h + (2 * v + h - 1) // h for h in range(2, r - 1))
            check(4 * v * pay >= cap * d * max(0, 24 * v - 50 * (j - 9) - 168))


@cache
def proper(a, S, n=68):
    # No contributing full single circle. Handle complete pairs separately.
    middle60.dense.verify(n, a, 200, S, 500, a, middle60.chords)
    *_, opts, sizes = boxes.interval_scan(a, proper=True)
    cap = max(S, max(sizes.values()))
    check(cap == audit.labels.capacities(a, a - 1)[-1] and cap < 3 * 19)
    check(3 * boxes.expansion(19) > audit.path.pure(a) // 6)
    ans = []
    for P in (49, 50):
        check(audit.path.full(n, a)[audit.labels.PRICES.index(P)] == 0)
        best = 144 if a % 2 == 0 else 0
        for v, j, d, t in opts:
            # The stored width can be below the actual chain count.
            # At D=0 that count is (v+11)/2.
            if d == 0 and v <= 25:
                check(j >= 15)
                t = min(t, 4)
            best = max(best, 16 * d + 24 * t - 4 * (P - 48) * (j - 9))
        for (v, j, d, t), (w, k, e, r) in combinations_with_replacement(opts, 2):
            if v + w <= cap:
                best = max(
                    best,
                    16 * (d + e) + 24 * min(6, t + r) - 4 * (P - 48) * (j + k - 18),
                )
        ans.append(best)
    return tuple(ans)


def excess(seq):
    q = len(seq)
    return (
        9 * comb(q, 2)
        - sum(i // 46 for i in range(9 * q))
        - sum(i // 22 for i in range(sum(seq) - 9 * q))
    )


def packing(demand, charges):
    # All amounts in sixteenths. Count rows >=23, then bound any extra
    # 22s in the 49 column with the same intersection constraints.
    full = {s: charges(68, s, audit.path.pure(s))[3:6:2] for s in range(22, 26)}
    cheap = {s: proper(s, S) for s, S in ((23, 34), (24, 39), (25, 45))}
    check(cheap == {23: (104, 64), 24: (216, 168), 25: (384, 336)})
    check(full[22] == (32, 0))
    check(excess((23,) * 8) < 0)
    check(2 * charges(68, 46, 1584)[2] == 16 * 1059)
    room = (demand(68)[3] - 8568, demand(68)[5] - 16 * 525)
    check(8568 == 16 * 534 + 24 == charges(68, 46, 1584)[2] + 16 * 6)
    check(16 * (534 + 9) - 4 * 36 <= 8568)
    seen = 0
    for q in range(1, 8):
        for seq in combinations_with_replacement(range(23, 26), q):
            if any(excess(seq[-i:]) < 0 for i in range(1, q + 1)):
                continue
            if seq[-1] < 24:
                continue
            # High lines ruled out before imposing the circle intersection test.
            check(sum(full[s][1] for s in seq) < room[1] + 1600)
            for count in product(*(range(seq.count(s) + 1) for s in range(23, 26))):
                loss = comb(sum(count), 2)
                if loss > excess(seq):
                    continue
                cost = [
                    sum(
                        k * full[s][i] + (seq.count(s) - k) * cheap[s][i]
                        for s, k in enumerate(count, 23)
                    )
                    for i in range(2)
                ]
                if cost[1] < room[1]:
                    continue
                for h in range(1, 69):
                    if excess(seq + (22,) * h) < loss:
                        break
                else:
                    raise ArithmeticError(seq)
                check(cost[0] + 32 * (h - 1) < room[0], seq, count, h, cost)
                seen += 1
    print("PASS sizes 24,25. Branches needing the 49 column", seen)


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
    check(proper(26, 49)[1] <= 16 * 30 and proper(23, 34)[1] <= 16 * 4)
    check(30 + 4 * 6 == 38 + 4 * 4 == 54)
    check(26 + 23 - 22 - 2 * 9 == 9)
    circles()
    packing(demand, charges)
