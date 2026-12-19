"""Lower bounds on intact triples after deleting common originals. See deletion64.md."""

from functools import cache
from itertools import combinations

from audit_120 import check


@cache
def ranks(s, t):
    return tuple(row for row in combinations(range(s), 3) if sum(row) == t)


@cache
def split(size, x, residue):
    return tuple(
        (i, j, size + (residue - i - j) % size)
        for i, j in combinations(range(size), 2) if (residue - i - j) % size < x
    )


def surviving(n, rows, budget=9):
    """Minimum number of disjoint-from-deletions triples. Each pair is used at most once."""
    masks = [0] * n
    pairs = set()
    for h, row in enumerate(rows):
        check(len(set(row)) == 3)
        for i in row:
            masks[i] |= 1 << h
        for pair in combinations(sorted(row), 2):
            check(pair not in pairs)
            pairs.add(pair)

    best = len(rows)

    def visit(mask, available, r):
        nonlocal best
        if r == 0:
            best = min(best, mask.bit_count())
            return
        order = sorted(((mask & masks[i]).bit_count(), i) for i in available)
        # For one additional deletion at degree d there are at least
        # (2d - (n-budget))_+ used pairs to other new deletions.
        gains = [3 * d - max(0, 2 * d - n + budget) for d, _ in order]
        while len(order) >= r:
            if mask.bit_count() - sum(gains[-r:]) // 3 >= best:
                return
            _, i = order.pop()
            gains.pop()
            visit(mask & ~masks[i], [j for _, j in order], r - 1)

    visit((1 << len(rows)) - 1, list(range(n)), budget)
    return best


def models():
    for s, first, stop in ((44, 60, 64), (45, 59, 60)):
        for t in range(first, stop + 1):
            yield s, "rank", t, ranks(s, t)
    for size in range(23, 29):
        for r in (0, 1):
            yield 44, "split", (size, r), split(size, 44 - size, r)


def verify():
    scores = {}
    for s, kind, key, rows in models():
        score = surviving(s, rows)
        check(score >= 78, s, key, score)
        scores.setdefault((s, kind), []).append(score)
    for h in (27, 28):
        for t in range(3):
            cost = sum((sum(row) - t) % h == 0 for row in combinations(range(h), 3))
            check(2 * (652 - 78 - cost) + 60 < h * (64 - h))
    print("PASS minimum after nine deletions", scores)


if __name__ == "__main__":
    verify()
