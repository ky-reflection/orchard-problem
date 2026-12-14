"""Forward partitions, unforced edge counts and a second packing replay."""

from itertools import combinations
from math import comb

import frontier60 as front
from audit_120 import check
from audit_exclusive68 import prices


def complement(adj, remaining, choices, k):
    # At most 111 of the pairs in any surviving 22-set can be free.
    sizes = [
        ((remaining & adj[i]).bit_count(), i) for i in range(31) if remaining >> i & 1
    ]
    edges = sum(d for d, i in sizes) // 2
    if edges <= 111:
        return
    check(k > 0)
    cost = sorted((v, i) for v, i in sizes if choices >> i & 1)
    if len(cost) < k:
        return
    # Deleting k vertices loses their degrees, with at most C(k,2)
    # edges counted twice.
    if edges - sum(d for d, i in cost[:k]) + comb(k, 2) <= 111:
        return
    _, i = cost[0]
    other = choices ^ (1 << i)
    complement(adj, remaining ^ (1 << i), other, k - 1)
    complement(adj, remaining, other, k)


def edges():
    cases = []
    for t in range(42, 49):
        cases.append([v for v in combinations(range(31), 3) if sum(v) == t])
    for N in range(17, 22):
        for t in (0, 1):
            cases.append(
                [
                    (i, j, N + r)
                    for r in range(31 - N)
                    for i, j in combinations(range(N), 2)
                    if (i + j + r) % N == t
                ]
            )
    mask = (1 << 31) - 1
    for rows in cases:
        adj = [mask ^ (1 << i) for i in range(31)]
        for row in rows:
            for i, j in combinations(row, 2):
                check(adj[i] >> j & 1)
                adj[i] ^= 1 << j
                adj[j] ^= 1 << i
        complement(adj, mask, mask, 9)
    print("PASS complementary edge counts", len(cases))


def pack():
    # Quarter units, with 22s included in the search tree from the start.
    prices = {
        22: [(8, 0)],
        23: [(26, 16), (36, 24)],
        24: [(54, 42), (78, 66)],
        25: [(96, 84), (116, 100)],
    }
    queue = [((), 0, 0, 0)]
    best = 0
    while queue:
        seq, full, x, y = queue.pop()
        if seq:
            check(
                4 * (2142 + x) < front.demand(68)[3]
                or 4 * (2100 + y) < front.demand(68)[5]
            )
            best = max(best, len(seq))
        for s in range(22, 1 + (seq[-1] if seq else 25)):
            cnt = len(seq) + 1
            H = sum(seq) + s
            need = min(
                sum(i // 46 for i in range(z)) + sum(i // 22 for i in range(H - z))
                for z in range(9 * cnt + 1)
            )
            for add, (a, b) in enumerate(prices[s]):
                if need + comb(full + add, 2) <= 9 * comb(cnt, 2):
                    queue.append(((*seq, s), full + add, x + a, y + b))
    print("PASS packing with 22s through", best, "rows")


def main():
    edges()
    pack()
    for m, h, S, U, M, cap in (
        (46, 35, 195, 230, 492, 492),
        (46, 35, 195, 240, 504, 504),
        (30, 29, 76, 134, 84, 84),
        (31, 30, 80, 144, 108, 114),
        (31, 29, 80, 134, 102, 102),
        (31, 29, 80, 134, 90, 96),
        (31, 29, 80, 128, 90, 90),
        (31, 28, 80, 124, 84, 84),
    ):
        check(prices(m, h, S, M)[U] <= cap)
    for M in range(516, 541, 6):
        check(prices(46, 35, 195, M)[264] <= M)
    print("PASS forward partitions at 68,46")


if __name__ == "__main__":
    main()
