"""Extra exclusions on 50 selected originals at n=70. See even70.md."""

from collections import Counter
from itertools import combinations
from math import gcd

import audit72 as audit
import audit_segment
import polyfan_flex_boxes as boxes
import fan_labels_dense_audit as dense
import oval_ends
from audit_120 import check


def segments(m, layers):
    k = 70 - m
    counts = audit_segment.triples(50)
    H = dense.lower_order(70, m, 50)
    check(H >= 67)
    start = 67 if m == 50 else 69
    for t in range(start, 74):
        c, d = t - 49, 98 - t
        for q in range(H, 148 - t):
            total = sum(counts[i] for i in range(t % q, 148, q))
            residues = Counter((t - i - j) % q for i, j in combinations(range(50), 2))
            smooth = sorted((v for z, v in residues.items() if z >= 50), reverse=True)
            tangent = sum(
                (t - 2 * i) % q < 50 and (t - 2 * i) % q != i for i in range(50)
            )
            separate = 2 + (c - 2) // 4 + (d - 2) // 4
            cap = max((2 * d + 1) // 5, 13, separate)
            chords = sum(smooth[: m - 50]) + min(k * ((q + 45) // 8), k * cap + tangent)
            check(1225 - 3 * total + 620 - 66 > 3 * chords, m, t, q)
        best = 0
        for h in range(d + 1):
            counts_by_level = layers(c, h) + layers(d, h)
            common = max((2 * d + 1) // 5, min(13, 2 * h))
            for r in range(k + 1):
                separate = min(14 * r, sum(min(r, b) for b in counts_by_level))
                best = max(best, separate + (k - r) * common)
        chords = best + 25 + (m - 50) * ((d + 1) // 2)
        check(1225 - 3 * counts[t] + 620 - 66 > 3 * chords, m, t)
    return tuple(range(start, 148 - start))


def inventory(N, x, high):
    totals = []
    for sigma in range(gcd(2, N)):
        bound = 0
        for mixed in (False, True):
            left, right, tangent = set(), set(), set()
            for p, q, d in high:
                if bool(d) != mixed:
                    continue
                for A, B in oval_ends.endpoints(N, x, p, q, d):
                    sets = [
                        {
                            (z % N, u, (u + e) % N)
                            for u in range(N)
                            if (2 * u + z + e - sigma) % N == 0
                        }
                        for z, e in (A, B)
                    ]
                    if all(sets):
                        left.update(sets[0])
                        right.update(sets[1])
                        tangent.update(t for s in sets for t in s if t[1] == t[2])
            count = min(len(left), len(right))
            bound += min(count, len(tangent)) if mixed else count
        totals.append(bound)
    return max(totals)


def weight(b):
    return 6 * b - max(0, 4 * b - 61)


def splits(m, options):
    k = 70 - m
    omitted = set()
    for N in range(26, 36):
        x = 50 - N
        models = list(options(N, x, 1))
        cap = max(p + q for p, q, d in models)
        many = k
        if 27 <= N <= 31:
            threshold = 15 if N <= 28 else 16
            high = [(p, q, d) for p, q, d in models if p + q >= threshold]
            check(
                all(
                    p + q == threshold or not list(oval_ends.endpoints(N, x, p, q, d))
                    for p, q, d in high
                )
            )
            cap = threshold
            many = min(k, inventory(N, x, high))
        D = 1225 - 3 * ((N * x - x + 1) // 2)
        need = 2 * (D + 620 - 66)
        bill = (
            many * weight(cap)
            + (k - many) * weight(cap - 1)
            + (m - 50) * weight(N // 2)
        )
        if bill >= need and m == 50:
            check(N == 29 and many == 1 and bill - 12 < need, m, N, many, bill, need)
            # At most one point below 15. To touch 18 P positions
            # otherwise, either fill both PP blocks or use two tangents.
            check(all(2 * p + d <= 18 for p, q, d in models if p + q >= 14))
            mixed = [
                (p, q, d) for p, q, d in models if p + q >= 15 and 2 * p + d == 18 and d
            ]
            full = 14 + inventory(N, x, mixed) + 1
            check(x * x - (17 * k + full) + (70 - x) > 132)
        elif bill >= need:
            check(
                (m, N) == (51, 29) and many == 1 and bill - 6 < need,
                m,
                N,
                cap,
                many,
                bill,
                need,
            )
            # Every exterior point has >=15 chords and the smooth spare
            # has 14, all QQ. Count the remaining defects on P.
            touched = max(2 * p + d for p, q, d in models if p + q >= 15)
            check(x * x - k * touched + (70 - x) > 132)
        omitted.update((N, y) for y in range(x, m - N + 1))
    return omitted


def joint(m, chords, omitted, sums, one, budget, primary, charges):
    """Compare the exceptional secondary against the restricted primary."""
    k = 70 - m
    a = k + 9
    limit = 642 if m == 49 else 666
    A, S = (221, 222) if m == 49 else (224, 226)
    check(primary == 16 * 672)

    # Recheck the unmarked piece cap away from the exceptional models.
    # When m=50 the length-50 AAA prices are checked separately.
    if m == 50:
        dense.path_prices(m, limit, 50, sums)
    else:
        dense.verify(70, m, A, S, 666, 49, chords, None, {(28, 21)}, (72,))
        check(audit.path.class_costs(one, budget, A, S, 666) <= 16 * 666)
        # Central flex at 24 cannot carry any mark. On the split the
        # interval available for flexes is shorter than two thirds.
        H = dense.lower_order(70, 49, 49)
        check(
            all(
                0 < abs(x + 2 * e - 72) < H
                for x in (23, 24, 25)
                for e in range(49)
                if e != x
            )
        )
        check(3 * (19 - 1) < 2 * 28)

    start = 68 if m == 49 else 72
    bad_splits = {(N, 49 - N) for N in range(26, 31)} if m == 49 else {(28, 21)}
    dense.verify(
        70,
        m,
        A,
        S,
        limit,
        49,
        chords,
        None,
        set(omitted) | bad_splits,
        tuple(range(start, 145 - start)),
    )
    reduced = audit.path.class_costs(one, budget, A, S, limit)
    check(reduced <= 16 * limit)
    # At most one additional chord per exterior point using a smooth spare.
    cap = max(chords(N, x, 1) for N, x in bad_splits) * k
    for t in range(start, 73):
        c, d = t - 48, 96 - t
        check(0 < c <= d)
        H = dense.lower_order(70, m, 49)
        for q in range(H, 145 - t):
            cap = max(cap, k * ((q + 45) // 8))
        cap = max(cap, k * max((2 * d + 1) // 5, 67 // 5, 58 // 4) + 25)
    cap += k * (m - 49)
    # Number of exterior pairs still usable with a primary-only point.
    usable = k
    check((m - 9) * k > 2 * cap + 2 * usable + 66)
    worst = charges(70, a, audit.path.pure(a))[1]

    # No priced circle of size a. Check a complete mixed pair separately.
    piece = 84 if m == 49 else 72
    check(audit.path.full(70, a)[audit.labels.PRICES.index(48)] <= 16 * piece)
    for kind, z, row in boxes.domains(a):
        if kind == "pair" or (kind == "circle" and z[0] == a):
            continue
        check(dense.priced(tuple(row), piece), a, kind, z)
    small = audit.labels.capacities(a, a - 1)
    pair = 2 * small[-1]
    if a == 30:
        dense.verify(70, a, 85, 75, 500, a, chords)
        pair = 75
    top = (
        audit.path.class_costs(small, audit.path.pure(a) // 6, small[-1], pair, piece)
        + 144
    )
    marks = 96 if m == 49 else 144
    check(top == 16 * (93 if m == 49 else 87))
    check(reduced + 144 + worst <= primary + marks + top)
    return top, marks
