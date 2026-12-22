"""Replay the price-three column, central triples and packing by other enumerations."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, isqrt

import audit_rays65
import fan_labels_boxes as alt
import outer64
import polyfan_side_audit as side
from audit_120 import check


class Audit(audit_rays65.Audit):
    filename = "centres62.csv"
    columns = [(54, 6)]


LIGHT = [6, 24, 39, 60, 84, 114, 141, 174, 207, 252]
HEAVY = [18, 30, 48, 90, 96, 132, 162, 204, 240, 0]
MARKS = [3, 4, 3, 6, 3, 4, 3, 4, 3]


def unit(u, v):
    return sum(abs(x - y) for x, y in zip(u, v)) == 2


def raw(v, j):
    return 12 * v + 159 - 27 * j


def replay():
    for m in range(21, 34):
        i = m - 24
        for r, (kind, cells) in enumerate(alt.models(m)):
            full = kind == "circle"
            if full and m == 33:
                check((62 - m) * (2 * m - 61) > 58 + 2 * m)
                continue
            centre = r == 0 and m in (24, 27)
            marks = MARKS[i] if full and i >= 0 else 6
            if full and i >= 0:
                # Enumerate the tangent rank first, then recover its pivot.
                pivots = [((r - 2 * x) % m, x) for x in range(m)]
                check(sum(min((3 * z - r) % m, (r - 3 * z) % m) <= 3
                          and min((z - e) % m, (e - z) % m) > 1 for z, e in pivots) <= marks)
            cap = (HEAVY if full else LIGHT)[i] if i >= 0 else 0
            low = LIGHT[i] if centre else cap
            first = next((u for u in range(30, len(cells) + 1)
                          if raw(u, isqrt(12 * u - 4) + 1) + 6 * marks > low), None)
            if first is None:
                continue
            for box, j in outer64.corners(cells, first):
                if raw(len(box), j) + 6 * marks <= low:
                    continue
                edges = [(u, v) for u, v in combinations(box, 2) if unit(u, v)]
                for v in range(len(box), first - 1, -1):
                    if raw(v, j) + 6 * marks <= low:
                        break
                    for gone in combinations(box, len(box) - v):
                        degree = dict.fromkeys(box.difference(gone), 0)
                        if sum(len(set(col)) for col in zip(*degree)) != j:
                            continue
                        for a, b in edges:
                            if a in degree and b in degree:
                                degree[a] += 1
                                degree[b] += 1
                        chains = sum(6 - d for d in degree.values()) // 2
                        cost = raw(v, chains) + 6 * min(marks, list(degree.values()).count(5))
                        check(cost <= cap)
                        if centre and cost > low:
                            check((0, 0, 0) in degree)
    print("PASS alternate labels, corner peeling and forced centres")


def strips():
    # Enumerate one interval at zero and one arbitrary interval. Scan all
    # intervals on the remaining axis by cumulative counts.
    for n in range(11, 17):
        size = n * (n - 5) // 2
        cap = LIGHT[2 * n - 24] if n >= 12 else 0
        for w in range(1, 2 * n + 1):
            if raw(size, 2 * w + 1) + 36 <= cap:
                continue
            for left in range(3, w + n - 3):
                counts = [0] * (2 * w + n)
                for right in range(left, w + n - 3):
                    for i in range(w):
                        if 3 <= right - i <= n - 3:
                            counts[i + right] += 1
                    if sum(counts) < 30:
                        continue
                    # At fixed upper endpoint optimize the lower endpoint.
                    points = 0
                    prior = None
                    for j, count in enumerate(counts):
                        start_cost = 27 * j - 12 * points
                        prior = start_cost if prior is None else max(prior, start_cost)
                        points += count
                        width = w + right - left + j + 2
                        if raw(points, width) + prior + 36 > cap:
                            v = 0
                            for low in range(j, -1, -1):
                                v += counts[low]
                                if v >= 30:
                                    check(raw(min(v, size), width - low) + 36 <= cap, n, w, v)
    print("PASS lifted strips by endpoint sums")


def nine():
    # Join four ranks to the last five. Count actual triples once each.
    result = defaultdict(set)
    for m in (23, 24, 25, 26, 27, 28, 29, 31, 32):
        parts = defaultdict(list)
        for back in combinations(range(4, m), 5):
            parts[sum(back) % m].append(back)
        for r in range(1 + int(m % 3 == 0)):
            for front in combinations(range(m - 5), 4):
                for back in parts[(3 * r - sum(front)) % m]:
                    if back[0] <= front[-1]:
                        continue
                    row = front + back
                    tangent = sum((r - 2 * x) % m in row and 3 * x % m != r for x in row)
                    triples = [(x, y, z) for x, y in combinations(row, 2)
                               if (z := (r - x - y) % m) > y and z in row]
                    h = len(triples)
                    if 3 * h + tangent < 27:
                        continue
                    if h == 10:
                        check((m, r) in ((24, 0), (27, 0)))
                        four = tuple(x for x in row if sum(x in e for e in triples) == 4)
                        check(four in triples and all(3 * x % m == 0 for x in four))
                    result[h].add(tangent)
    check({k: max(v) for k, v in result.items()} == {7: 7, 8: 4, 9: 3, 10: 6})
    print("PASS complementary rank sums, degrees and tangencies")


def totals():
    # Forward iteration. Add the most expensive rows first.
    rates = sorted(((price, i + 24, heavy) for heavy, levels in enumerate((LIGHT, HEAVY))
                    for i, price in enumerate(levels) if price), reverse=True)
    for n, top, target in ((61, 28, 396), (62, 33, 519)):
        f = n - 4
        for a, b in combinations((30, 30, 31, 31, 32, 32), 2):
            for k in range(max(0, a + b - n), 10):
                unmatched = (a - k) * (b - k) - (n + k - a - b) * (a - k)
                check(unmatched - f > 2 * a + 2 * b)
        states = {(0, 0, 0, 0): 0}
        for value, a, full in rates:
            if a > top:
                continue
            for (q, s, b, large), old in list(states.items()):
                for i in range(1, n * (n - 1) // 180 - q + 1):
                    big = large + i * full * (a >= 30)
                    c = b + i * full * (a != 30)
                    d, r = divmod(s + i * a, n)
                    load = d * (d - 1) * n + 2 * d * r
                    if big > 1 or load + c * (c - 1) > 9 * (q + i) * (q + i - 1):
                        break
                    key = q + i, s + i * a, c, big
                    states[key] = max(states.get(key, 0), old + value * i)
        check(max(states.values()) == target)
        need = n * (n - 1) - 2 * f + F(123460 * f - 587280 * (4 * f - 12), 35840)
        check(2 * need > target)
        print("PASS forward packing", n, F(target, 2), need)


if __name__ == "__main__":
    side.main(rim=True, corner=Audit())
    replay()
    strips()
    nine()
    totals()
