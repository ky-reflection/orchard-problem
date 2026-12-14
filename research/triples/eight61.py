"""Necessary circle structure for (61,24). This case remains open."""

from itertools import combinations, combinations_with_replacement
from math import comb
import circle68
import compact60 as base
from audit_120 import check
from side_boxes_audit import masks


def eight():
    # At least one of the two sides scores 28. A side scoring more
    # than 28 must use seven internal triples.
    high = 28
    p, zero = circle68.shared(24, 0, 8, high)
    check(p == 35 and len(zero) == 3)
    for row in zero:
        check(sum(sum(t) % 24 == 0 for t in combinations(row, 3)) == 7)
    # The nonzero sum has no seven-triple subset, even at zero tangencies.
    p, one = circle68.shared(24, 1, 8, 21)
    check(p == 28)
    graphs = []
    for row in one:
        lines = {frozenset(t) for t in combinations(row, 3) if sum(t) % 24 == 1}
        check(len(lines) < 7)
        tangent = {
            frozenset((x, (1 - 2 * x) % 24)) for x in row if (1 - 2 * x) % 24 in row
        }
        if 3 * len(lines) + 2 * len(tangent) == 28:
            graphs.append(
                (lines, tangent, {x: sum(x in t for t in lines) for x in row})
            )
    check(len(graphs) == 15)
    for a, b in combinations_with_replacement(graphs, 2):
        check(not circle68.compatible(a, b))


def ordinary(kind, z, sub):
    sites = [
        pt
        for pt in sub
        if sum(tuple(a + b for a, b in zip(pt, w)) in sub for w in base.boxes.MOVES)
        == 5
    ]
    check(len(sites) == 3)
    if kind == "rank":
        used = {x for pt in sub for x in pt}
        check(22 in used and all(i in used or i + 1 in used for i in range(1, 22)))
        pivots = sorted(
            i
            for pt in sites
            for i in pt
            if max(set(pt) - {i}) - min(set(pt) - {i}) == 4
        )
        check((z, pivots) in ((34, [4, 18, 20]), (35, [3, 5, 19])))
        center = 19 if z == 34 else 4
        check(0 < abs(3 * center - z) < 24)
    else:
        check({pt[0] for pt in sub} == set(range(1, 8)))
        check(kind == "split" and z[:2] == (9, 15))
        check({pt[0] for pt in sites} == {3, 4, 5})


def price():
    # On a full circle with nonzero sum, translate and reflect to sum 1.
    # Only three pivots can have a flex in a unit gap.
    check([x for x in range(1, 24, 2) if (3 * x - 1 + 3) % 24 <= 6] == [1, 9, 17])
    for kind, z, cells in base.boxes.domains(24):
        if len(cells) < 30 or kind == "pair":
            continue
        circle = kind == "circle" and z[0] == 24
        if circle and z[1] % 3 == 0:
            continue
        cap = 6 if circle else 2
        A, B, C = (
            [t for t in masks(col) if t[1].bit_count() >= 30] for col in zip(*cells)
        )
        for a, X in A:
            for b, Y in B:
                if (X & Y).bit_count() < 30:
                    continue
                for c, Z in C:
                    mask = X & Y & Z
                    j = a + b + c
                    v = mask.bit_count()
                    extra = 30 if circle else 60
                    D = 24 * v - 54 * (j - 9) - 168
                    if v < 30 or D + extra <= cap:
                        continue
                    check(D + extra - 54 <= cap)
                    box = [pt for i, pt in enumerate(cells) if mask >> i & 1]
                    for size in range(v, 29, -1):
                        bill = D - 24 * (v - size)
                        if bill + extra <= cap:
                            break
                        for sub in combinations(box, size):
                            deg = base.boxes.degrees(set(sub))
                            if sum(i * k for i, k in deg.items()) != 6 * size - 2 * j:
                                continue
                            if bill + min(extra, 10 * deg[5]) <= cap:
                                continue
                            check(not circle and (size, j) == (33, 21))
                            ordinary(kind, z, sub)
                            check(bill + 20 <= cap)


def verify():
    check(base.COLUMNS[2] == (54, 3) and base.COLUMNS[0] == (54, 5))
    base.high_line(61, 2, 100)
    top = 61 * 60 // 180
    check(top == 20 and top * 18 < 4 * (base.demand(61, 2) + 100))
    circle68.circles()
    eight()
    price()
    goal = 4 * base.demand(61)
    # First bound all full rows, then count nonzero sums separately.
    allowed = set()
    for a in range(top + 1):
        for b in range(top + 1 - a):
            q = a + b
            if sum(i // 61 for i in range(24 * q)) > 7 * comb(q, 2) + comb(a, 2):
                continue
            if 30 * a + 6 * b + 2 * (top - q) >= goal:
                allowed.add(a)
    check(allowed == set(range(5, 11)), allowed)
    print(
        "PASS partial 61,24 requires 5 to 10 full circles with sum zero after translation"
    )


if __name__ == "__main__":
    verify()
