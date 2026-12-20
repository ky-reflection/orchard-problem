"""Reverse enumeration with an explicit cut through every possible hole."""

from functools import cache
from itertools import combinations
from math import comb

import arc65
import middle60
from audit_120 import check


def slot(u, r):
    return 4 * (u // 2) + r * (u % 2)


@cache
def curves(first, second, third):
    # Sample at the endpoints and midpoint of each half, then
    # reconstruct the middle coefficient independently.
    values = []
    for r in range(5):
        a, b, c = [tuple(slot(i, r) for i in pair) for pair in (first, second, third)]
        dx = (b[0] - a[0]) * (c[1] - b[1])
        dy = (b[1] - a[1]) * (c[0] - b[0])
        values.append(dy - dx)
    return sum(
        1 << j
        for j, (a, b, c) in enumerate((values[:3], values[2:]))
        if max(a, c, 4 * b - a - c) > 0
    )


def paths(N, x, t, h, limit, halves=3):
    triples = {}
    for i, j in combinations(range(x), 2):
        third = h - N + (t - i - j - h) % N
        triples[tuple(sorted((2 * i, 2 * j, 2 * third + 1)))] = (i, j)
    check(len(triples) == comb(x, 2))
    yield from lifted_paths(triples, limit, halves)


def lifted_paths(triples, limit, allowed=3):
    """Enumerate up to two intervals after choosing all three lifts."""
    before, jump = {}, {}
    height = [{}, {}]
    for point in sorted(triples):
        a, b, c = point
        same = []
        earlier = []
        for u, v, w in before:
            if w < a:
                earlier.append((u, v, w))
            elif u < a and v > b and w < c and u + v + w == a + b + c:
                same.append((u, v, w))
        before[point] = same
        jump[point] = earlier
        for i in (0, 1):
            height[i][point] = 1 + max((height[i][p] for p in same), default=0)
        height[1][point] = max(
            height[1][point], 1 + max((height[0][p] for p in earlier), default=0)
        )

    def visit(v, remaining, after, halves, chosen):
        if len(chosen) + height[remaining][v] <= limit:
            return
        chosen = chosen + (triples[v],)
        if len(chosen) > limit:
            yield tuple(sorted(chosen))
        for w in before[v]:
            mask = halves if after is None else halves & curves(w[::2], v[::2], after[::2])
            if mask:
                yield from visit(w, remaining, v, mask, chosen)
        if remaining:
            for w in jump[v]:
                yield from visit(w, 0, None, halves, chosen)

    for v in triples:
        yield from visit(v, 1, None, allowed, ())


def reverse():
    for (N, x), (limit, cap, number) in arc65.LIMITS.items():
        count = 0
        for t in range(N):
            rows = set()
            for h in range(x, N):
                rows.update(paths(N, x, t, h, limit))
            count += len(rows)
            prices = arc65.weights(rows, limit)
            check(sum(prices.values()) <= cap)
            for row in rows:
                check(sum(1 - prices[edge] for edge in row) <= limit)
        check(count == number)
        print("PASS reverse order and all cuts", N, x, count, flush=True)


def packing(n, m, s, N, sigma):
    """Optimize over pencil counts instead of charging for mixed records."""
    x = s - N
    tangents = sum((sigma - 2 * i) % N < x for i in range(N))
    internal = sum((sigma - i - j) % N < x for i, j in combinations(range(N), 2))
    cap = comb(N, 2) - internal + tangents
    goal = comb(s, 2) - 3 * internal
    f = n - 4
    target = max(
        goal - f + ((n - s + 1) // 2 if n % 2 == 0 else 0),
        (goal + (n - s) * (2 * s - n + 1) - f + 2) // 3,
    )
    base, extra, _ = arc65.LIMITS.get((N, x), (x, 0, None))
    # Remove only the part of p paid by the selected pair weights.
    seen = {}
    for p, q, d in middle60.options(N, x, 1):
        seen[q, d] = max(seen.get((q, d), 0), min(p, base) if q > d else p)
    states = {(0, 0): 0}
    steps = [seen] * (n - m) + [{(N // 2, 0): 0, (0, 0): x // 2}] * (m - s)
    for options in steps:
        following = {}
        for (u, v), a in states.items():
            for (q, d), p in options.items():
                # A smooth spare can supply fewer chords than its maximum.
                if v + d > tangents:
                    continue
                index = min(cap, u + q), v + d
                following[index] = max(following.get(index, 0), a + p)
        states = following
    upper = extra + max(v + q for (q, d), v in states.items())
    check(upper < target, n, m, N, x, sigma, upper, target)


if __name__ == "__main__":
    reverse()
    for N, x in arc65.LIMITS:
        s = N + x
        if s == 45:
            for m in range(47, 51):
                for sigma in range(1 + int(N % 2 == 0)):
                    packing(64, m, s, N, sigma)
            continue
        for m in range(s, 49 if s == 46 else 53):
            for sigma in range(1 + int(N % 2 == 0)):
                packing(65, m, s, N, sigma)
    print("PASS direct oval and mixed mark packings")
