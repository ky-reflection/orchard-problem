"""Small connected pieces, in units of 6v - 12j + 66.

Nonpair models only. The complete pair has its own lifted profile.
See fan-labels-boxes.md. Uses the Python standard library.
"""

from functools import cache
from itertools import product

import fan_labels as labels


def check(condition, *args):
    if not condition:
        raise ArithmeticError(args)


def models(m):
    """One copy at the exact support length, in unit-step coordinates."""
    for residue in range(3):
        yield "circle", [(i // 3, j // 3, k // 3) for _, i, j, k in labels.circle(m, residue)]
    for t in range(12, 3 * (m - 1) // 2 + 1):
        yield "rank", [(i, j, k) for _, i, j, k in labels.rank(m, t)]
    for x in range(4, min(m - 8, m // 2) + 1):
        for parity in (0, 1):
            yield "split", [
                (i, -(j // 2), -(k // 2)) for _, i, j, k in labels.split(m - x, x, parity)
            ]
    if m % 2 == 0 and m // 2 >= 8:
        yield "repeat", [(-i, j, k) for _, i, j, k in labels.repeat(m // 2)]
    # Two paths on one component occupy x+y-2 grid gaps and leave a gap.
    # Take the smallest permissible circle N=x+y-1.
    if m % 2 == 1:
        s = (m + 1) // 2
        for x in range(4, s // 2 + 1):
            yield "separate", [(-i, j, k) for _, i, j, k in labels.separate(x, s - x)]


def intervals(vals):
    return [(u, v) for u in vals for v in vals if u < v]


def degree_five(rows, bounds, v, j):
    cells = [r for r in rows if all(a <= z <= b for z, (a, b) in zip(r, bounds))]
    check(len(cells) == v, v, j)
    degree = [
        sum(sum(abs(i - k) for i, k in zip(r, w)) == 2 for w in cells) for r in cells
    ]
    check(6 * v - sum(degree) >= 2 * j)
    if 6 * v - sum(degree) != 2 * j:
        return None
    return degree.count(5)


@cache
def _exact(m):
    best, shapes = -6, set()
    for kind, rows in models(m):
        if len(rows) < 8:
            continue
        check(len(set(rows)) == len(rows) and len(set(map(sum, rows))) == 1, m, kind)
        X, Y, Z = [sorted(set(col)) for col in zip(*rows)]
        xints, yints, zints = map(intervals, (X, Y, Z))
        for (a, b), (c, d) in product(xints, yints):
            counts = {z: 0 for z in Z}
            for i, k, z in rows:
                if a <= i <= b and c <= k <= d:
                    counts[z] += 1
            total = sum(counts.values())
            if total < 8 or 6 * total - 12 * max(10, b - a + d - c + 4) + 66 < 0:
                continue
            for e, f in zints:
                widths = b - a + 1, d - c + 1, f - e + 1
                j = max(10, sum(widths))
                v = sum(counts[z] for z in Z if e <= z <= f)
                fee = 6 * v - 12 * j + 66
                best = max(best, fee)
                if fee == 0 and m <= 22:
                    check(j == sum(widths), m, kind, widths)
                    n5 = degree_five(rows, ((a, b), (c, d), (e, f)), v, j)
                    if n5 is not None:
                        shapes.add((kind, v, j, tuple(sorted(widths)), n5))
    return best, frozenset(shapes)


def max_fee(m):
    """Upper bound on one piece with v>=8. Clamp negative bounds to -6."""
    check(12 <= m <= 25, m)
    return max(_exact(a)[0] for a in range(12, m + 1))


def zero_shapes(m):
    """All possible zero-fee signatures at m<=22, with counts of degree five."""
    check(12 <= m <= 22, m)
    return set().union(*(_exact(a)[1] for a in range(12, m + 1)))


def verify():
    for m, target in enumerate((-6,) * 9 + (0, 0, 6, 18, 24), 12):
        check(max_fee(m) == target, m, max_fee(m))
    check(not zero_shapes(20))
    small = {(k, 19, 15, (5, 5, 5), 0) for k in ("circle", "rank", "split")}
    check(zero_shapes(21) == small, zero_shapes(21))
    extra = {
        (k, v, j, width, count)
        for k in ("circle", "rank", "split")
        for v, j, width, count in (
            (21, 16, (5, 5, 6), 0),
            (23, 17, (5, 6, 6), 1),
            (25, 18, (6, 6, 6), 2),
        )
    }
    extra.add(("circle", 27, 19, (6, 6, 7), 3))
    check(zero_shapes(22) == small | extra, zero_shapes(22))
    for N in range(8, 13):
        for j, w in enumerate(labels.pair_profile(N)):
            if j >= 10 and w >= 48:
                check(w - 12 * j + 66 <= -6, N, j, w)
    print("PASS small pieces through 25, zero-fee shapes through 22 and complete pairs")


if __name__ == "__main__":
    verify()
