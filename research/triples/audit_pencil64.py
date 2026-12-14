"""Replay the 27-circle test by constructing bijections from one pivot."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import (
    combinations,
    combinations_with_replacement,
    islice,
    permutations,
    product,
)
from math import comb

import numpy as np

import audit_boundary60 as alt
from audit_120 import check


def reserve():
    _, den, t = alt.read("boundary60.csv")
    x, e, a = (Fraction(t[key][0], den[0]) for key in ("X", "E", "A"))
    least = []
    for r in range(4, 14):
        capacity = r * (89 - r) // 2
        available = comb(r, 2) * x + 4 * (comb(r, 2) + r - 3) * e - 2 * r * a
        # Maximize the allowance per site over all widths directly.
        rate = max(
            Fraction(24 * v + 318 - 54 * (w - (-2 * v // w)), 4 * v)
            for w in range(2, r - 1)
            for v in range(8, capacity + 1)
        )
        least.append(available - capacity * max(rate, 0))
    check(min(least) > 80)
    print("PASS minimum high-line reserve", min(least))


def core():
    selected = set()

    def ignore(_):
        pass

    for index, (kind, rows) in enumerate(alt.domains(27)):
        for box, width in alt.boxes(rows):
            if 24 * len(box) - 54 * (width - 9) - 168 + 60 <= 82:
                continue
            amount = alt.test(
                box, width, 6, 82, report=selected.add if index == 0 else ignore
            )
            if amount > 82:
                check(kind == "circle")
    common = set.intersection(*map(set, selected))
    centres = {
        tuple(sorted((9 * i - d) % 27 for i, d in enumerate(pt))) for pt in common
    }
    check(len(selected) == 277 and len(centres) == 31)
    print("PASS peeled common sites", len(selected), len(centres), flush=True)
    return centres


def candidates(k, n):
    # Check every subset for each normalized sum. Each complete pair
    # is either a tangency or a member of exactly one internal triple.
    p = comb(k, 2)
    rows = iter(combinations(range(n), k))
    count = 0
    while block := list(islice(rows, 60000)):
        count += len(block)
        a = np.array(block, dtype=np.int32).T
        bits = sum(1 << x for x in a)
        for r in range(2 if n == 27 else 1):
            complete = sum(
                (bits >> ((r - x - y) % n)) & 1 for x, y in combinations(a, 2)
            )
            tangent = sum(
                ((bits >> ((r - 2 * x) % n)) & 1) * ((3 * x - r) % n != 0) for x in a
            )
            check(np.all((complete - tangent) % 3 == 0))
            for i in np.flatnonzero(complete >= p - k):
                yield (
                    block[i],
                    r,
                    int((complete[i] - tangent[i]) // 3),
                    int(tangent[i]),
                    n,
                )
    check(count == comb(n, k))


@cache
def pencils(row, r, n):
    result = {}
    for x in row:
        groups = []
        for i in range(n + 1):
            group = tuple(
                y for y in row if y != x and (x + 2 * y - r) % (2 * n) in (i, 2 * n - i)
            )
            if group:
                groups.append(group)
        result[x] = groups
    return result


def align(left, right):
    if len(left) != len(right):
        return
    for seq in (right, right[::-1]):
        for i in range(len(seq)):
            order = seq[i:] + seq[:i]
            if all(len(a) == len(b) for a, b in zip(left, order)):
                yield order


def matches(first, second):
    # All images of the first pivot, both senses, every starting
    # direction and both swaps inside each double direction.
    A, r, _, _, n = first
    B, s, _, _, m = second
    P, Q = pencils(A, r, n), pencils(B, s, m)
    x = A[0]
    source = (x,) + sum(P[x], ())
    triples = [t for t in combinations(A, 3) if sum(t) % n == r]
    missing = [(i, j) for i, j in combinations(A, 2) if (r - i - j) % n not in A]
    for y in B:
        for order in align(P[x], Q[y]):
            for groups in product(*(permutations(g) for g in order)):
                image = dict(zip(source, (y,) + sum(groups, ())))
                if any(
                    (image[i] + image[j] + image[h]) % m != s for i, j, h in triples
                ):
                    continue
                if any((s - image[i] - image[j]) % m not in B for i, j in missing):
                    continue
                for u in A[1:]:
                    mapped = [set(map(image.get, g)) for g in P[u]]
                    if not any(
                        all(block == set(g) for block, g in zip(mapped, seq))
                        for seq in align(mapped, Q[image[u]])
                    ):
                        break
                else:
                    yield image


def verify(k, centres):
    p = comb(k, 2)
    by_t = defaultdict(list)
    for n in (25, 26, 27):
        for record in candidates(k, n):
            by_t[record[2]].append(record)
    tests = survivors = 0
    for t, group in by_t.items():
        for first in group:
            if 3 * t + 2 * first[3] < p:
                continue
            for second in group:
                if 3 * t + first[3] + second[3] < p:
                    continue
                tests += 1
                for image in matches(first, second):
                    survivors += 1
                    check(first[-1] == second[-1] == 27)
                    check(k == 9 and first[1] == second[1] == 0)
                    check(len({x % 3 for x in image}) == 1)
                    check(
                        any(
                            tuple(sorted(map(image.get, t))) in centres
                            for t in combinations(first[0], 3)
                            if t in centres
                        )
                    )
    check(tests == {7: 10917, 8: 7062, 9: 38}[k])
    check(survivors == {7: 0, 8: 0, 9: 60}[k])
    print("PASS direct pencil bijections", k, tests, survivors, flush=True)


def restrictions():
    # Choose sizes first, then split each size into its two rate classes.
    high = {27: 132, 26: 54, 25: 22}
    low = {27: 82, 26: 40, 25: 8}
    gross = best = 0
    counts = [0, 0, 0]
    for q in range(1, 20):
        for sizes in combinations_with_replacement(high, q):
            if any(
                alt.load(60, sum(sizes[:k])) > 9 * comb(k, 2) for k in range(1, q + 1)
            ):
                continue
            gross = max(gross, sum(high[x] for x in sizes))
            for a, b, c in product(*(range(sizes.count(x) + 1) for x in high)):
                first = [27] * a + [26] * b + [25] * c
                rest = list(sizes)
                for x in first:
                    rest.remove(x)
                value = sum(high[x] for x in first) + sum(low[x] for x in rest)
                if value * 181 < 62385:
                    continue
                if any(
                    alt.load(60, sum(first[:i]) + sum(rest[:j]))
                    > 9 * comb(i + j, 2) - 3 * comb(i, 2)
                    for i in range(len(first) + 1)
                    for j in range(len(rest) + 1)
                ):
                    continue
                check(a <= 2 and (a or rest.count(27) >= 3))
                check(27 in rest or rest.count(26) >= (5 if a == 1 else 2))
                counts[a] += 1
                best = max(best, value)
    check((gross, best, counts) == (660, 460, [5, 16, 14]), counts)
    print("PASS independent restrictions at 60 27", counts)


if __name__ == "__main__":
    reserve()
    common = core()
    for size in (7, 8, 9):
        verify(size, common)
    alt.packing(64)
    restrictions()
