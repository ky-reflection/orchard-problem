"""Independent replay at (61,24) by peeling, subset sums and permutations."""

from itertools import combinations, permutations, product
from math import comb

import numpy as np

import fan_labels_boxes as alt
from audit_120 import check


def triple(p):
    return tuple(sorted((8 * i - x) % 24 for i, x in enumerate(p)))


def core():
    kind, rows = next(alt.models(24))
    check(kind == "circle" and len(rows) == len(set(map(triple, rows))))
    todo = [frozenset(rows)]
    seen = set()
    positive = set()
    while todo:
        box = todo.pop()
        if box in seen:
            continue
        seen.add(box)
        j = 0
        for i, col in enumerate(zip(*box)):
            lo, hi = min(col), max(col)
            j += hi - lo + 1
            for edge in (lo, hi):
                sub = frozenset(p for p in box if p[i] != edge)
                if len(sub) >= 30:
                    todo.append(sub)
        for v in range(len(box), 29, -1):
            bill = 24 * v - 54 * (j - 9) - 168
            if bill + 30 <= 0:
                break
            check(bill + 30 <= 54)
            for sub in combinations(box, v):
                degree = [0] * v
                for a, b in combinations(range(v), 2):
                    if sum(abs(x - y) for x, y in zip(sub[a], sub[b])) == 2:
                        degree[a] += 1
                        degree[b] += 1
                check(sum(degree) <= 6 * v - 2 * j)
                if sum(degree) != 6 * v - 2 * j:
                    continue
                sites = tuple(map(triple, sub))
                marks = sum(
                    d == 5
                    and any(
                        x % 8 == 0 and {(x + 10) % 24, (x - 10) % 24} <= set(t)
                        for x in t
                    )
                    for t, d in zip(sites, degree)
                )
                if bill + 10 * marks > 0:
                    check(22 * (24 * v - 168) - 1190 * (j - 9) + 209 * marks <= 603)
                    positive.add(frozenset(sites))
    common = set.intersection(*map(set, positive))
    check(len(positive) == 10 and len(common) == 19)
    for a, b, c in common:
        check(
            (a + b + c) % 24 == 0
            and all(4 <= g <= 12 for g in (b - a, c - b, 24 + a - c))
        )
    print("PASS independent core", len(positive), len(common))
    return common


def subsets(k, r):
    # Count by position in the shared subset, including both tangent orientations.
    rows = np.array(list(combinations(range(24), k)), dtype=np.int16)
    t = sum(
        ((rows[:, i] + rows[:, j] + rows[:, h] - r) % 24 == 0).astype(np.int16)
        for i, j, h in combinations(range(k), 3)
    )
    b = sum(
        ((2 * rows[:, i] + rows[:, j] - r) % 24 == 0).astype(np.int16)
        for i, j in permutations(range(k), 2)
    )
    check(len(rows) == comb(24, k) and max(b) <= k)
    for i in np.flatnonzero(3 * t + b >= comb(k, 2) - k):
        yield tuple(rows[i].tolist()), int(t[i]), int(b[i])


def normalize(row):
    return min(
        tuple(sorted((s * x + d) % 24 for x in row))
        for s in (1, -1)
        for d in (0, 8, 16)
    )


def structure(row, common):
    lines = {t for t in combinations(row, 3) if sum(t) % 24 == 0}
    missing = {(a, b) for a, b in combinations(row, 2) if (-a - b) % 24 not in row}
    blocks = {}
    for x in row:
        blocks.setdefault(sum(x in t for t in lines), []).append(x)
    return (
        lines,
        lines & common,
        missing,
        tuple(tuple(blocks[d]) for d in sorted(blocks)),
    )


def pencil(row, i):
    # Traverse the half-circle from the fixed point -x/2.
    x = row[i]
    order = []
    for z in range(25):
        block = {
            j for j, y in enumerate(row) if i != j and (2 * y + x) % 48 in (z, 48 - z)
        }
        if block:
            order.append(block)
    return order


def cyclic(a, b):
    start = b.index(a[0])
    return any(
        all(g == b[(start + d * i) % len(b)] for i, g in enumerate(a)) for d in (1, -1)
    )


def verify(k, common):
    rows = list(subsets(k, 0))
    if k == 7:
        scores = {(t, b) for _, t, b in subsets(7, 1)}
        check(
            all(
                3 * t + b + c < 21
                for row, t, b in rows
                if {4, 12, 20} <= set(row)
                for u, c in scores
                if u == t
            )
        )
    reps = {normalize(row) for row, _, _ in rows}
    data = {row: structure(row, common) for row in reps}
    survivors = set()
    for row, (lines, forced, missing, blocks) in data.items():
        source = sum(blocks, ())
        pencils = [pencil(source, i) for i in range(k)]
        for other, (L, F, M, B) in data.items():
            if tuple(map(len, blocks)) != tuple(map(len, B)) or len(lines) != len(L):
                continue
            if len(missing) + len(M) + 3 * len(lines) > comb(k, 2):
                continue
            for images in product(*(permutations(g) for g in B)):
                target = sum(images, ())
                image = dict(zip(source, target))

                def send(t):
                    return tuple(sorted(map(image.get, t)))

                if any(send(t) not in L for t in lines) or any(
                    send(t) in M for t in missing
                ):
                    continue
                if any(send(t) in F for t in forced):
                    continue
                if all(cyclic(p, pencil(target, i)) for i, p in enumerate(pencils)):
                    survivors.update((row, other))
    expected = {(0, 1, 2, 3, 21, 22, 23), (0, 3, 6, 9, 15, 18, 21)}
    check(survivors == (expected if k == 7 else set()))
    check(all({4, 12, 20}.isdisjoint(row) for row in survivors))
    print("PASS independent intersections", k, len(rows), len(reps), sorted(survivors))


if __name__ == "__main__":
    common = core()
    for k in (7, 8):
        verify(k, common)
