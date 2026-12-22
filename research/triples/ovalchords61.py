"""Cyclic lists for a 41-point split at 61. See ovalchords61.md."""

import csv
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path

import arc65
import audit_arc65
import audit_lists60
import deletion64
import middle60
import splits60
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")
LIMIT = {
    (22, 18): -1,
    (22, 20): -1,
    (23, 18): -1,
    (24, 16): 1,
    (24, 18): 2,
    (25, 16): 7,
    (26, 14): 9,
    (26, 16): 9,
}


def intervals(N, x, t):
    """One interval lifted from its first (leftmost) root."""
    groups = defaultdict(list)
    for i, j in combinations(range(x), 2):
        roots = sorted((2 * i, 2 * j, 2 * ((t - i - j) % N) + 1))
        for _ in range(3):
            groups[sum(roots)].append((*roots, (i, j)))
            roots = roots[1:] + [roots[0] + 2 * N]
    paths = defaultdict(list)
    for total, group in groups.items():
        shifted = [
            (i + 2 * N, j + 2 * N, k + 2 * N, e)
            for i, j, k, e in groups.get(total - 6 * N, ())
        ]
        prev = {}
        for a, b, c, e in sorted(group + shifted):
            cur = [(a, None, None, 3, (e,))] if a < 2 * N else []
            for (i, j, k), starts in prev.items():
                if not (i < a and j > b and k < c):
                    continue
                left, right = arc65.increment(i, a), arc65.increment(k, c)
                for z, u, v, mask, path in starts:
                    if z + 2 * N <= c:
                        continue
                    if u is not None:
                        mask &= arc65.half_mask(u, v, left, right)
                    if mask:
                        cur.append((z, left, right, mask, path + (e,)))
            prev[a, b, c] = cur
            for z, _, _, mask, path in cur:
                paths[len(path)].append((z, c, mask, path))
    return paths


@cache
def cyclic(N, x, t):
    def space(c, z):
        return min(2, sum(i % N < x for i in range(c // 2 + 1, (z + 1) // 2)))

    paths = intervals(N, x, t)
    answer = set()
    for p, first in paths.items():
        if p > 6:
            for z, c, _, path in first:
                answer.add((path, space(c, z + 2 * N)))
        for b, second in paths.items():
            if p + b <= 6:
                continue
            by_span = defaultdict(list)
            for f, g, s, other in second:
                by_span[f, g].append((s, other))
            fitting = {}
            for z, c, r, path in first:
                if (z, c) not in fitting:
                    fitting[z, c] = [
                        (max(space(c, f), space(g, z + 2 * N)), options)
                        for (f, g), options in by_span.items()
                        if c < f and g < z + 2 * N
                    ]
                for room, options in fitting[z, c]:
                    for s, other in options:
                        if r & s:
                            answer.add((path + other, room))
    return answer


def certificate(reverse=False):
    check(arc65.outside(61, 41, 21, 20, 20) < 201)
    todo = {
        (N, t, tau)
        for N in range(22, 27)
        for t in range(N)
        for tau in splits60.tangencies(N, 41 - N)
    }
    gaps = {}
    with TABLE.open(encoding="ascii") as stream:
        rows = csv.reader(stream)
        check(next(rows) == "N t tau base unit pay oval mixed edges".split())
        for row in rows:
            N, t, tau, base, u, r, b, c = map(int, row[:-1])
            todo.remove((N, t, tau))
            x = 41 - N
            values = dict(tuple(map(int, term.split("="))) for term in row[-1].split())
            check(u > 0 and r >= 0 and 0 <= b <= u and c >= 0 and 0 <= base <= 6)
            check(all(0 <= i < comb(x, 2) and v > 0 for i, v in values.items()))
            fee = {e: values.get(i, 0) for i, e in enumerate(combinations(range(x), 2))}

            def compare(p, q, d, cost):
                check(u * (p + q) <= r + b * q + c * d + cost, N, t, tau, p, q, d, cost)

            for p, q, d in middle60.options(N, x, 1):
                if q == d and p <= 6:
                    compare(p, q, d, 0)
            if reverse:
                replay(N, x, t, base, fee, compare)
            else:
                for path, room in cyclic(N, x, t):
                    for d in range(room + 1):
                        compare(len(path), d, d, sum(fee[e] for e in path))
                for p, q, d, edges in splits60.inequalities(N, t, base, 41):
                    if q > d:
                        compare(p, q, d, sum(values.get(e, 0) for e in edges))
            T = (N * x - tau) // 2
            count = 20 * r + (comb(N, 2) - T + tau) * b + tau * c + sum(values.values())
            key = N, tau
            gap = 401 - T + 2 * (LIMIT[key] + 1) - Fraction(count, u)
            check(gap > 0, key, t, gap)
            gaps[key] = min(gaps.get(key, gap), gap)
    check(not todo and gaps.keys() == LIMIT.keys())
    print(
        "PASS",
        "rotated cuts" if reverse else "cyclic lists",
        min(gaps.values()),
        flush=True,
    )


@cache
def rotations(N, x, t):
    # Cut immediately before any of the 2N slots. A tangent, if
    # present, can be chosen as the cut. Its slot is not a PPP root.
    result = set()
    for cut in range(2 * N):
        points = {}
        for i, j in combinations(range(x), 2):
            triple = tuple(
                sorted(
                    cut % 2 + (v - cut) % (2 * N)
                    for v in (2 * i, 2 * j, 2 * (t - i - j) + 1)
                )
            )
            points[triple] = (i, j)
        check(len(points) == comb(x, 2))
        lifts = {e: v for v, e in points.items()}
        for path in audit_arc65.lifted_paths(points, 6):
            result.add((path, 0))
            if cut % 2 or cut >= 2 * x:
                continue
            lo = min(lifts[e][0] for e in path)
            if not lo:
                continue
            hi = max(lifts[e][-1] for e in path)
            room = sum(not lo <= ((2 * i - cut) % (2 * N)) <= hi for i in range(x))
            result.add((path, min(room, 2)))
    return result


def replay(N, x, t, base, fee, compare):
    for path, d in rotations(N, x, t):
        compare(len(path), d, d, sum(fee[e] for e in path))
    for p, q, d in middle60.options(N, x, 1):
        if q <= d or p > base:
            continue
        if not p or q == 1 or audit_lists60.ends(N, x, p, q, d):
            compare(p, q, d, 0)
    seen = set()
    for cut in range(x, N):
        for path in audit_arc65.paths(N, x, t, cut, base):
            lifts = [cut - N + (t - i - j - cut) % N for i, j in path]
            lo = max(max(lifts), max(j for i, j in path)) + 1
            hi = min(min(lifts) + 1, min(i for i, j in path)) + N - 1
            if (path, lo, hi) in seen:
                continue
            seen.add((path, lo, hi))
            bill = sum(fee[e] for e in path)
            for q, d in audit_lists60.viable(N, x, len(path), lo, hi):
                compare(len(path), q, d, bill)


def circles():
    for m, goal in enumerate((4, 8, 10, 11, 16, 20, 18, 22, 25), 21):
        for t in range(1 + int(m % 3 == 0)):
            rows = [r for r in combinations(range(m), 3) if (sum(r) - t) % m == 0]
            check(deletion64.surviving(m, rows) >= goal, m, t)
    print("PASS exterior triples on circles")


if __name__ == "__main__":
    certificate()
    circles()
    certificate(True)
