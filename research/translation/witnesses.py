"""Explicit partial Steiner triple systems with a large common translation.

No solver or search. The quadratic pass audits each pair in the construction.
Run without -O. Use --emit N to print the triples as zero-based integer labels.
"""

import argparse
from collections import Counter
from itertools import combinations
from math import comb

CASES = ((10, 20), (10, 50), (10, 60), (10, 80), (19, 46))


def seed(k):
    if k == 10:
        # Four disjoint 1-factors of K6, with 5 as the extra vertex.
        for i in range(4):
            yield i, 5, i + 6
            for d in (1, 2):
                yield (i - d) % 5, (i + d) % 5, i + 6
        yield 6, 7, 8
    elif k == 19:
        # Orchard/NineteenData.lean, predicate marked on distinct arguments.
        for i, j in combinations(range(18), 2):
            z = (-i - j) % 18
            if j < z:
                yield i, j, z
        for i in (1, 5, 7, 11, 13, 17):
            yield i, (-2 * i) % 18, 18
    else:
        raise ValueError("expected seed size 10 or 19")


def blocks(k, m):
    # Label k*g+i represents (i,g) in Z/k x Z/m.
    # Replace every fibre with 3g=0 by the seed.
    for g in range(m):
        if (3 * g) % m == 0:
            for a, b, c in seed(k):
                yield k * g + a, k * g + b, k * g + c
    for x, y in combinations(range(k * m), 2):
        g, i = divmod(x, k)
        h, j = divmod(y, k)
        if g == h and (3 * g) % m == 0:
            continue
        z = k * ((-g - h) % m) + (-i - j) % k
        if y < z:
            yield x, y, z


def common_step(table, q):
    """Read the entire partial injection and audit the path loss in linear time."""
    assert len(q) == len(set(q)) == 10
    n = len(table)
    arrows = {}
    for x in range(n):
        z = table[x][q[0]]
        if z < 0:
            continue
        y = table[z][q[1]]
        if y >= 0 and all(table[x][i] == table[y][j] != -1 for i, j in zip(q, q[1:])):
            arrows[x] = y
    targets = set(arrows.values())
    assert len(targets) == len(arrows)
    starts = set(range(n)) - targets
    singles = sum(x not in arrows for x in starts)
    doubles = sum(x in arrows and arrows[x] not in arrows for x in starts)
    centres = {p for p in targets if p in arrows and arrows[p] in arrows}
    missing = n - len(arrows)
    assert len(centres) == n - 3 * missing + 2 * singles + doubles
    return arrows, centres, missing, singles, doubles


def cyclic_control(fake_arrows):
    """Compare the full arrow graph with the realized cyclic 500-point orchard."""
    n = 500
    table = [[-1] * n for _ in range(n)]
    for x, y in combinations(range(n), 2):
        z = (-x - y) % n
        if z not in (x, y):
            table[x][y] = table[y][x] = z
    assert sum(row.count(-1) - 1 for row in table) == 2 * 499
    arrows, core, e, s, t = common_step(table, [50 * i for i in range(10)])
    # Map each fake fibre g to the congruence class g modulo 50.
    def relabel(x):
        return x // 10 + 50 * (x % 10)

    assert arrows == {relabel(x): relabel(y) for x, y in fake_arrows.items()}
    assert (len(core), e, s, t) == (480, 20, 20, 0)
    assert len(common_step(table, list(range(10)))[1]) == 463
    assert not common_step(table, list(range(9)) + [10])[0]
    print("cyclic n=500  D=499  t3=41417  same arrow graph after relabelling")


def verify(k, m):
    n = k * m
    table = [[-1] * n for _ in range(n)]
    t = 0
    for a, b, c in blocks(k, m):
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            assert 0 <= x < n and x != y and table[x][y] == -1
            table[x][y] = table[y][x] = z
        t += 1
    degrees = Counter(row.count(-1) - 1 for row in table)
    assert all(d % 2 == (n - 1) % 2 for d in degrees)
    defect = comb(n, 2) - 3 * t
    assert 2 * defect == sum(d * count for d, count in degrees.items())
    assert defect == n - 4 * (3 if m % 3 == 0 else 1)
    formula = n * (n - 3) // 6 + 1
    assert t > formula

    # Scalar relaxation of REVERSE.md only. No geometric strips are asserted.
    price = 90 * defect - 288
    slack = 1277 * price - 128 * n * (n - 1) - 2122 * defect
    assert (price - 2 * defect) % 8 == 0 and slack >= 0

    # A local obstruction using just three arrows and two internal triples.
    if k == 10:
        q, first, second = list(range(10)), (0, 5, 6), (1, 5, 7)
    else:
        q, first, second = list(range(9, 19)), (1, 4, 9), (2, 5, 9)
    for a, b, c in (first, second):
        assert table[q[a]][q[b]] == q[c]
    assert sum(second) - sum(first) == 2
    for x in (k + 3, k + 2, k + 1):
        for i in range(9):
            assert table[x][q[i]] == table[x - 1][q[i + 1]] != -1

    # The nine products all give the same arrow on a union of cycles.
    domain = {x for x in range(n) if 2 * (x // k) % m != 0}
    f = {x: (x // k) * k + (x - 1) % k for x in domain}
    assert set(f.values()) == domain
    for x, y in f.items():
        for i in range(9):
            assert table[x][i] == table[y][i + 1] != -1
    arrows, centres, e, s, t2 = common_step(table, list(range(10)))
    assert domain <= centres and all(arrows[x] == y for x, y in f.items())
    core = len(domain)
    assert core == n - 2 * k and core >= 70 and 5 * core >= 4 * n + 14
    print(f"n={n}  D={defect}  t3={t}  F={formula}  core={len(centres)}  (e,s,t)=({e},{s},{t2})  "
          f"J={price}  slack={slack}  degrees={dict(sorted(degrees.items()))}")
    if n == 500:
        cyclic_control(arrows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=int, choices=[k * m for k, m in CASES])
    args = parser.parse_args()
    if not __debug__:
        parser.error("verification needs assertions enabled")
    for k, m in CASES:
        if args.emit is None:
            verify(k, m)
        elif args.emit == k * m:
            for block in blocks(k, m):
                print(*sorted(block))
