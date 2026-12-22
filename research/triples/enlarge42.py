"""Enlarge the 42-point split to all occupied grid positions. See window43.md."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, gcd

import audit_arc65
import audit_lists60
import disk42
import middle60
import selection63
from audit_120 import check


@cache
def lists(N, span, limit, halves):
    # Rotate the last oval mark to -1. All PP roots are in (-1,L).
    L = N - 1 - span
    rows = []
    for t in range(N):
        triples = {}
        for i, j in combinations(range(L), 2):
            w = (t - i - j + 1) % N - 1
            if w < L:
                slots = tuple(sorted((2 * i, 2 * j, 2 * w + 1)))
                triples[slots] = (i, j)
        for path in audit_arc65.lifted_paths(triples, limit, halves):
            rows.append((t, path))
    return rows


def spans(N, q, p, d):
    check(q > d and q >= 2)
    for s, length, _ in audit_lists60.travel(N, q):
        if s + 1 + max(2 * p, 3 * p - 6) <= N:
            if length == N if d == 2 else length + 2 - d <= N:
                yield s


def endpoint_pairs(occupied, a, s, q):
    """At order 25 keep the two actual endpoint lines, up to oval translation."""
    z = (a + s) % 25

    def possible(r, steps, left, used):
        if not steps:
            return r == s and left == 0
        for u in range(1, s - r - steps + 2):
            if steps > 1 and (a + r + u) % 25 in occupied:
                continue
            for v in range(1, (left - u - 3 * (steps - 1)) // 2 + 1):
                ratio = u // gcd(u, v), v // gcd(u, v)
                if used.count(ratio) < 2 and possible(
                    r + u, steps - 1, left - u - 2 * v, used + [ratio]
                ):
                    return True
        return False

    result = set()
    for span, length, _ in audit_lists60.travel(25, q):
        if span != s:
            continue
        for i in range(26 - length):
            j = 25 - length - i
            if (i == 0) != (a in occupied) or (j == 0) != (z in occupied):
                continue
            if possible(0, q - 1, length, []):
                # Negative second entries distinguish these keys from PP pairs.
                result.add(((a, -1 - min(i, 25 - i)), (z, -1 - min(j, 25 - j))))
    return result


def pack(rows, target):
    """Can disjoint records pay target? Prune by charging one unit per hit."""
    if target <= 0:
        return True
    needs = rows
    for _ in range(target):
        if not needs:
            return False
        counts = Counter(e for row in needs for e in row)
        e = max(counts, key=lambda k: (counts[k], k))
        needs = {r: w - (e in r) for r, w in needs.items() if w > int(e in r)}
    row = max(rows, key=rows.get)
    used = set(row)
    if pack({r: w for r, w in rows.items() if used.isdisjoint(r)}, target - rows[row]):
        return True
    return pack({r: w for r, w in rows.items() if r != row}, target)


def records(N, h, limit, options, halves):
    x = 42 - N
    by_case = defaultdict(dict)
    for q in sorted({q for p, q, d in options if p + q > limit}):
        sizes = {(s, p, d) for p, r, d in options if r == q and p + q > limit
                 for s in spans(N, q, p, d)}
        for s in sorted({s for s, p, d in sizes}):
            paths = lists(N, s, limit - q, halves)
            if not paths:
                continue
            # Either immediate neighbour would give a 43-point split.
            for extra in combinations(range(x + 1, N - 1), h):
                occupied = set(range(x)).union(extra)
                for a in range(N):
                    z = (a + s) % N
                    d = int(a in occupied) + int(z in occupied)
                    if sum((a + i) % N not in occupied for i in range(s + 1)) < q - d:
                        continue
                    ends = endpoint_pairs(occupied, a, s, q) if N == 25 else [()]
                    if not ends:
                        continue
                    shift = (z + 1) % N
                    allowed = {(i - shift) % N for i in occupied}
                    for t, path in paths:
                        if (s, len(path), d) not in sizes:
                            continue
                        if any(i not in allowed or j not in allowed for i, j in path):
                            continue
                        pairs = tuple(sorted(tuple(sorted(((i + shift) % N, (j + shift) % N)))
                                             for i, j in path))
                        rows = by_case[extra, (t + 3 * shift) % N]
                        for end in ends:
                            key = pairs + end
                            rows[key] = max(rows.get(key, 0), len(path) + q - limit)
    return by_case


def verify(cases):
    for N, h in sorted(cases):
        x = 42 - N
        y = x + h
        k = 19 - h
        options = {(p, q, d) for p, q, d in middle60.options(N, y, 2)
                   if p or q <= disk42.zero(N, x, d)}
        # Also include smooth originals outside the grid.
        options.add((y // 2, 0, 0))
        tangents = [y] if N % 2 else range(x, x + 2 * h + 1, 2)
        demands = []
        for tau in tangents:
            T = (N * y - tau) // 2
            demands.append((selection63.need(61, 42 + h, T), comb(N, 2) - T + tau))
        if (N, h) not in ((25, 1), (26, 1), (26, 2)):
            cap = N - 4
            for p, q, d in options:
                if 2 * p + q > cap:
                    for s in set(spans(N, q, p, d)):
                        check(not lists(N, s, p - 1, 3), N, h, p, q, d, s)
            gap = min(B - (cap * k + Q) // 2 for B, Q in demands)
            check(gap > 0, N, h)
            print("PASS enlarged split price", N, h, gap)
            continue
        limit = 11 + h
        target = min(B for B, Q in demands) - limit * k
        check(target > 0)
        for halves in ((1, 2) if N == 25 else (3,)):
            groups = records(N, h, limit, options, halves)
            for key, rows in groups.items():
                check(not pack(rows, target), N, h, halves, key)
            print("PASS enlarged split packing", N, h, halves, target, len(groups))
