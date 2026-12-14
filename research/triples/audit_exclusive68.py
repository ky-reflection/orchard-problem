"""Replay the two-row arithmetic with forward knapsacks and raw budgets."""

from collections import Counter
from functools import cache
from itertools import combinations

import audit72 as audit
import exclusive68 as ex
import frontier60 as frontier
from audit_120 import check


@cache
def prices(m, h, S, M):
    # Add cheap classes in increasing order. At most one class is larger
    # than S/2. Its complement specifies when to use it.
    one = audit.labels.capacities(m, h)
    total = audit.path.pure(m) // 6
    sizes = range(8, one[-1] + 1)
    fee = [0] * (one[-1] + 1)
    weight = [0] * len(fee)
    for v in sizes:
        j = 6 + sum(b < v for b in one)
        weight[v] = v + j + 3
        gain = min(M, 6 * v - 12 * j + 66)
        if gain > 0:
            for t in range(v, len(fee)):
                fee[t] = max(fee[t], fee[t - v] + gain)
    small = [0] * (total + 1)
    result = small.copy()
    # A class larger than S can only occur alone.
    for v in range(S + 1, one[-1] + 1):
        for i in range(weight[v], total + 1):
            result[i] = max(result[i], fee[v])
    for b in range(S // 2 + 1):
        if b in sizes:
            for i in range(weight[b], total + 1):
                small[i] = max(small[i], small[i - weight[b]] + fee[b])
        v = S - b
        if v > b and v in sizes:
            for i in range(weight[v], total + 1):
                result[i] = max(result[i], small[i - weight[v]] + fee[v])
    return [max(a, b) for a, b in zip(result, small, strict=True)]


def check_degrees(m):
    # Reconstruct the split triples from every residue, counting
    # incidences separately at the oval and pseudoline points.
    for x in range(4, m // 2 + 1):
        N = m - x
        profiles = set()
        for t in range(N):
            line = [sum((t - i - 2 * j) % N == 0 for j in range(N)) for i in range(x)]
            line = [(N - z) // 2 for z in line]
            oval = [x - int((t - 2 * j) % N < x) for j in range(N)]
            check(sum(oval) == 2 * sum(line))
            costs = (sum(line), sum(sorted(oval + line)[: m - 9]))
            if t < 2:
                counts = Counter()
                for j, k in combinations(range(N), 2):
                    i = (t - j - k) % N
                    if i < x:
                        counts.update((j, k, N + i))
                check(costs == ex.profile([counts[j] for j in range(m)]))
                profiles.add(costs)
            else:
                check(costs in profiles)
    for t in range(3 * m - 2):
        # Count legal partners of each rank directly.
        counts = []
        for i in range(m):
            partners = sum(
                0 <= t - i - j < m and len({i, j, t - i - j}) == 3 for j in range(m)
            )
            check(partners % 2 == 0)
            counts.append(partners // 2)
        direct = Counter(
            i for row in combinations(range(m), 3) if sum(row) == t for i in row
        )
        check(counts == [direct[i] for i in range(m)])


@cache
def budgets(n, m):
    check_degrees(m)
    _, S = ex.LIMITS[n, m]
    upper = min(audit.K(n, m), audit.path.pure(m)) // 6
    idx = audit.labels.PRICES.index(48)
    pair = audit.path.full(n, m)[idx] // 16
    if pair and m > audit.path.circle(n):
        pair = min(pair, ex.oval68.pair(n, m)[idx] // 16)
    out = [(0, 0, pair)]
    for u in range(upper + 1):
        h = max(
            a
            for a in range(12, min(m, audit.path.circle(n)) + 1)
            if a == 12 or a * (a - 3) <= 6 * u
        )
        for M, t, g in ex.exceptions(n, m):
            if u < t:
                continue
            b = prices(m, h, S, M)[u]
            if m <= 35:
                b = min(b, ex.side_boxes.bound(m)[0] // 16)
            out.append((u, max(g, 3 * u - 9 * ((m - 1) // 2)), b))
    return out


def main():
    for (n, m, a), expected in ex.TARGETS.items():
        # At most nine common points. Test each possible intersection.
        best = 0
        for z in range(m + a - n, 10):
            x, y = m - z, a - z
            limit = audit.K(n, m) + 3 * z * y + z * (z - 1)
            ceiling = x * (m - 1) + y * (a - 1) + audit.defect(n)
            for u, d, p in budgets(n, m):
                for v, e, q in budgets(n, a):
                    if p + q <= best or 6 * (u + v) > limit:
                        continue
                    if m + a - z == n and 2 * d + 2 * e + x * y > ceiling:
                        continue
                    best = p + q
        check(
            best == expected and 16 * (best + 18) < frontier.demand(n)[1], n, m, a, best
        )
        print("PASS exclusive", n, m, a, best + 18)
    j = frontier.side.COLUMNS.index((49, 3))
    bill = sum(
        frontier.charges(68, a, audit.path.pure(a))[j] for a in (45, 25, 24, 24, 24, 24)
    )
    check(bill == 9752 and bill < frontier.demand(68)[j])
    print("PASS six rows at 68", bill / 16, frontier.demand(68)[j] / 16)


if __name__ == "__main__":
    main()
