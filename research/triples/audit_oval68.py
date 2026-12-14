"""Forward partitions and direct circle counts for oval68.md."""

from itertools import combinations

import audit72 as audit
import frontier60
import oval68
from audit_120 import check


def parts(one, total, p):
    # Unbounded knapsack on positive pieces. A zero-price filler is
    # unnecessary because all later size constraints are upper bounds.
    best = [0] * (total + 1)
    for v in range(8, min(one[-1], total) + 1):
        j = 6 + sum(x < v for x in one)
        gain = 96 * v - 4 * p * (j - 9) - 672
        if gain <= 0:
            continue
        for u in range(v, total + 1):
            best[u] = max(best[u], best[u - v] + gain)
    return best


def forward(one, budget, S, p):
    costs = parts(one, one[-1], p)
    room = [0] * (budget + 1)
    best = 0
    # At most one class exceeds S/2. Add it when the precise
    # complementary upper bound on all other classes becomes available.
    def wt(v):
        return v + 9 + sum(x < v for x in one)

    for v in range(S // 2 + 1):
        if 8 <= v <= one[-1]:
            w = wt(v)
            for i in range(w, budget + 1):
                room[i] = max(room[i], room[i - w] + costs[v])
        x = S - v
        if v < x <= one[-1] and wt(x) <= budget:
            best = max(best, costs[x] + room[budget - wt(x)])
    return max(best, room[-1])


def verify():
    for n, m, h, S in ((63, 34, 33, 103), (67, 36, 34, 119)):
        one = audit.labels.capacities(m, h)
        budget = audit.K(n, m) // 6
        for p in frontier60.calc.P[:-1]:
            check(
                forward(one, budget, S, p) == oval68.classes(one, budget, S, p), n, m, p
            )
    for N in range(17, 23):
        n = 63 if N == 17 else 67
        eligible = sum(min(i - j + N, j - i) >= 3 for i, j in combinations(range(N), 2))
        # Work in half steps, covering a grid direction and an open gap.
        for u in range(6, 2 * N - 5):
            missing = sum(abs(2 * i - u) <= 2 for i in range(3, N - 2))
            check(missing >= 2)
        cap = eligible - (N - 6)
        prices = oval68.pair(n, 2 * N)
        for p in frontier60.calc.P[:-1]:
            check(
                prices[audit.labels.PRICES.index(p)]
                == parts(audit.labels.strip(N), cap, p)[-1],
                N,
                p,
            )
    for n, m, a, peak in ((66, 45, 30, 618), (68, 44, 33, 624)):
        k = n - m
        worst = 0
        for u in range(audit.K(n, m) // 6 + 1):
            U = min(
                audit.path.pure(a),
                audit.K(n, m) + frontier60.calc.extra(n, m, a) - 6 * u,
            )
            primary = frontier60.charges(n, m, 6 * u)[1]
            other = frontier60.charges(n, a, U)[1]
            # Count missing exclusive cross pairs after applying the
            # matching budget to the residual primary pairs.
            chords = m * (m - 1) // 2 - 3 * u
            if (n - a) * k - 2 * (chords + k) > audit.defect(n):
                h = max(x for x in range(12, a) if x * (x - 3) <= U)
                other = min(
                    other, oval68.no_circle(n, a, max(h, 29 if a == 30 else 31))
                )
            worst = max(worst, primary + other)
        check(worst == 16 * peak < frontier60.demand(n)[1], n, m, worst)
        print("PASS maximal secondary", n, m, a, peak)
    print("PASS forward partitions and oval grids")


if __name__ == "__main__":
    verify()
