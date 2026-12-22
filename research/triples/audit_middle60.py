"""Check chord layers by peeling and oval gaps by unordered enumeration."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations

import audit_segment
import middle60
import oval_ends
from audit_120 import check


@cache
def peel(c, h, excluded=()):
    # Work with a nonintegral gap h + 1/3, in thirds of a step.
    pending = [
        sorted((3 * i, 3 * j, 3 * (c - h - i - j) - 1))
        for j in range(1, c)
        for i in range(min(j, c - j))
        if c - i - j not in excluded
    ]
    counts = []
    while pending:
        rest = [
            (a, b, d)
            for a, b, d in pending
            if any(x < a and y > b and z < d for x, y, z in pending)
        ]
        check(len(rest) < len(pending))
        counts.append(len(pending) - len(rest))
        pending = rest
    check(sorted(counts) == sorted(middle60.layers(c, h, excluded)), c, h)
    return counts


@cache
def aggregate(c, d, k):
    # For r separate pencils a level loses one slot for each
    # candidate after the first r. Count instead by columns.
    s = c + d + 1
    other = max((2 * d + 1) // 5, (s + 18) // 5)
    best = k * other
    for h in range(d + 1):
        widths = peel(c, h) + peel(d, h)
        slots = 0
        for r in range(1, k + 1):
            slots += sum(w >= r for w in widths)
            value = min(slots, r * ((s + 9) // 4)) + (k - r) * other
            best = max(best, value)
    check(best == middle60.combined(c, d, k))
    return best


def gap_lists(N, q):
    # Choose a multiset in increasing order of (travel, jump).
    # The ratio is jump / oval increment. No primitive table.
    used = Counter()

    def visit(left, available, low, span, jump):
        if not left:
            yield span, N - available, jump
            return
        for travel in range(low[0], available - 3 * (left - 1) + 1):
            for a in range(travel - 2, 0, -2):
                key = travel, a
                slope = Fraction(2 * a, travel - a)
                if key < low or used[slope] == 2:
                    continue
                used[slope] += 1
                yield from visit(
                    left - 1, available - travel, key, span + a, max(a, jump)
                )
                used[slope] -= 1

    return set(visit(q - 1, N, (3, 1), 0, 0))


def oval(size):
    total = 0
    for N in range(size - 23, 32):
        x = size - N
        H = N - x
        threshold = 15 if size == 50 and N <= 28 else 16
        high = [
            (p, q, d)
            for p, q, d in middle60.options(N, x, 1)
            if p + q >= threshold or (size == 50 and N == 29 and (p, q, d) == (8, 7, 2))
        ]
        inventories = {}
        for q in {q for _, q, _ in high}:
            data = gap_lists(N, q)
            check(data == set(oval_ends.gaps(N, q)))
            inventories[q] = data
            total += len(data)

        for sigma in range(1 + (N % 2 == 0)):
            # Enumerate the actual oval pairs. Assign one of the two
            # oriented separations to each chord, zero to a tangent.
            records = []
            for i in range(N):
                for j in range(i, N):
                    z = (sigma - i - j) % N
                    if (z < H) == (i == j):
                        continue
                    for e in {(i - j) % N, (j - i) % N}:
                        records.append((z, e, i, j))
            first, last, tangent = set(), set(), set()
            plain_left, plain_right, extra = set(), set(), set()
            for u, v in combinations(records, 2):
                for (z, e, i, j), (w, f, a, b) in ((u, v), (v, u)):
                    # Only an initial tangent is lifted before hole zero.
                    span = w - z + N * (i == j)
                    if not 0 < span < N:
                        continue
                    for p, q, d in high:
                        if (i == j) + (a == b) != d or span + 1 + 3 * p - 6 > N:
                            continue
                        if not any(
                            span == s
                            and travel + e + f == N
                            and (i != j or N - z <= jump)
                            and (a != b or w - H + 1 <= jump)
                            for s, travel, jump in inventories[q]
                        ):
                            continue
                        if p + q < threshold:
                            check(i == j and a == b)
                            extra.update((i, a))
                            continue
                        check(p + q == threshold)
                        if size == 50 and not d:
                            plain_left.add((i, j))
                            plain_right.add((a, b))
                            continue
                        first.add((i, j))
                        last.add((a, b))
                        if i == j:
                            tangent.add(i)
                        if a == b:
                            tangent.add(a)
            bound = min(len(first), len(last))
            if size == 50:
                bound = min(bound, len(tangent)) + min(
                    len(plain_left), len(plain_right)
                )
                check(
                    bound <= (1, 8, 1, 4, 9)[N - 27] and len(extra) <= 2,
                    N,
                    sigma,
                    bound,
                    extra,
                )
                continue
            if all(d for _, _, d in high):
                bound = min(bound, len(tangent))
            needed = 1275 - 3 * ((N * x - x + 1) // 2) + 640 - 67
            check(3 * (300 + bound) < needed, N, sigma, bound)
    print("PASS oval inventories", size, total, "gap summaries")


if __name__ == "__main__":
    stats = Counter()
    for (n, m), (length, *_) in middle60.ROWS.items():
        if m > length:
            audit_segment.verify(n, m, length + 1, stats, aggregate)
    for t in range(66, 70):
        bound = aggregate(t - 46, 92 - t, 19)
        u = sum(sum(r) == t for r in combinations(range(47), 3))
        tangents = sum(t - i == 2 * j and i != j for i in range(47) for j in range(47))
        check(bound + u + tangents <= 541)
    oval_ends.central_sums(aggregate)
    for m in (50, 51, 52):
        middle60.even70.segments(m, peel)
    print("PASS chord layers", peel.cache_info().currsize, "orders")
    oval(50)
    oval(51)
