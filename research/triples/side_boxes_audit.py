"""Replay the boxes with bitsets and an unbounded knapsack."""

from bisect import bisect_left
from functools import cache
from itertools import accumulate
import audit72 as audit
from audit_120 import check
import polyfan_flex_boxes as direct
import side_boxes as gen


def masks(col):
    levels = range(min(col), max(col) + 1)
    rows = [sum(1 << i for i, z in enumerate(col) if z == x) for x in levels]
    for lo in range(len(rows)):
        mask = rows[lo]
        for hi in range(lo + 1, len(rows)):
            mask |= rows[hi]
            yield hi - lo + 1, mask


@cache
def scan(m):
    sizes = [0] * (4 * m)
    seen = set()
    for kind, _, cells in direct.domains(m):
        if kind == "pair" or len(cells) < 24:
            continue
        mins = tuple(map(min, zip(*cells)))
        norm = tuple(
            sorted(tuple(z - low for z, low in zip(row, mins)) for row in cells)
        )
        if norm in seen:
            continue
        seen.add(norm)
        a, b, c = sorted([list(masks(col)) for col in zip(*cells)], key=len)
        for x, u in a:
            if u.bit_count() < 24:
                continue
            for y, v in b:
                ab = u & v
                total = ab.bit_count()
                if total < 24 or total < 2 * (x + y + 2) - 10:
                    continue
                for z, w in c:
                    j = x + y + z
                    h = (ab & w).bit_count()
                    if h >= max(24, 2 * j - 10):
                        sizes[j] = max(sizes[j], h)
    return tuple(accumulate(sizes, max))


def fill(limit, options):
    result = [0] * (limit + 1)
    for cost, amount in options:
        if amount > 0:
            for i in range(cost, limit + 1):
                result[i] = max(result[i], result[i - cost] + amount)
    return result


def main():
    for m in range(23, 36):
        boxes = list(scan(m))
        merged = [
            max(int(gen.profile(k)[min(j, 4 * k - 1)]) for k in range(23, m + 1))
            for j in range(4 * m)
        ]
        check(boxes == merged, m, boxes, merged)
        one = audit.labels.capacities(m, m)
        L = audit.path.pure(m) // 6
        for p, limit in zip(gen.d.P, gen.bound(m), strict=True):
            sites = fill(
                one[-1],
                (
                    (
                        v,
                        96 * v
                        - 672
                        - 4
                        * p
                        * (max(bisect_left(boxes, v), 6 + bisect_left(one, v)) - 9),
                    )
                    for v in range(24, min(boxes[-1], one[-1]) + 1)
                ),
            )
            result = fill(
                L,
                (
                    (v + 9 + bisect_left(one, v), sites[v])
                    for v in range(24, len(sites))
                ),
            )[-1]
            if m % 2 == 0:
                N = m // 2
                ix = audit.labels.PRICES.index(p)

                def unexpanded(profile):
                    return audit.curve.amounts(profile, profile[-1], -1)[ix]

                result = max(
                    result,
                    unexpanded(audit.labels.strip(N))
                    + unexpanded(audit.labels.capacities(N, N, True)),
                )
            check(result <= limit, m, p, result, limit)
    print("PASS independent boxes and partitions 23..35")


if __name__ == "__main__":
    main()
