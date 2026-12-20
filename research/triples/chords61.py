"""Weighted path exclusions inside open rows. See chords61.md."""

import csv
from itertools import combinations
from pathlib import Path

import audit72
import audit_segment
import chains64
import fan_labels_dense_audit as dense
import lists60
import selection63
from audit_120 import check


TABLE = Path(__file__).with_suffix(".csv")
# First reflected sum, largest ambient smooth population, outside triples required.
CASES = {
    (61, 41): (59, 41, 4),
    (61, 43): (58, 49, 0),
    (62, 43): (60, 43, 0),
    (62, 44): (57, 49, 0),
}


def target(n, s, t, q=None):
    counts = audit_segment.triples(s)
    total = (
        counts[t] if q is None else sum(counts[j] for j in range(t % q, 3 * s - 2, q))
    )
    outside = CASES[n, s][2]
    need = max(
        selection63.need(n, s, total),
        (
            (n * (n - 1) // 2 - (n - 4)) // 3
            - total
            - (n - s) * (n - s - 1) // 2
            + 2 * outside
        ),
    )
    tangents = sum(
        0 <= k < s and k != i
        for i in range(s)
        for k in [(t - 2 * i) % q if q else t - 2 * i]
    )
    return total, need, tangents


def finite():
    for (n, s), (first, last, _) in CASES.items():
        gap = 1000
        for t in range(first, 3 * (s - 1) // 2 + 1):
            for m in range(s, last + 1):
                for q in range(dense.lower_order(n, m, s), 3 * (s - 1) - t + 1):
                    count, need, tau = target(n, s, t, q)
                    if 6 * count > audit72.K(n, m):
                        continue
                    check(s < q < 2 * (s - 1))
                    if s == 41 and q >= 59:
                        check(need - tau >= 186)
                        continue
                    cost = (n - m) * chains64.finite(q, s, t)
                    cost += sum(selection63.spare(s, t, q)[: m - s])
                    check(cost < need, n, s, t, m, q, cost, need)
                    gap = min(gap, need - cost)
        print("PASS finite path", n, s, gap)


def literal():
    todo = {
        (n, s, t, g)
        for (n, s), (first, _, _) in CASES.items()
        for t in range(first, 3 * (s - 1) // 2 + 1)
        for g in range(2 * s - 1 - t)
    }
    least = {}
    with TABLE.open(encoding="ascii") as stream:
        for n, s, t, widths, fees in list(csv.reader(stream))[1:]:
            n, s, t = int(n), int(s), int(t)
            charges = dict(tuple(map(int, p.split("="))) for p in fees.split())
            _, need, tau = target(n, s, t)
            goal = need - tau
            if s == 41:
                check(goal >= 186)
                goal = 186
            for g in map(int, widths.split()):
                todo.remove((n, s, t, g))
                spent = lists60.upper(
                    t, g, charges, end=s - 1, others=n - s, spares=CASES[n, s][1] > s
                )
                delta = lists60.UNIT * goal - spent
                check(delta > 0, n, s, t, g, delta)
                least[n, s] = min(delta, least.get((n, s), delta))
    check(not todo)
    print("PASS path margins in 1/10000", least)


def survive(size, rows, threshold, limit=9):
    """Can the specified deletions leave fewer than threshold triples?"""
    stars = [0] * size
    for i, triple in enumerate(rows):
        for x in triple:
            stars[x] |= 1 << i

    def visit(active, candidates, left):
        if active.bit_count() < threshold:
            return False
        if not left:
            return True
        degrees = sorted(((stars[i] & active).bit_count(), i) for i in candidates)
        while len(degrees) >= left:
            if active.bit_count() - sum(d for d, _ in degrees[-left:]) >= threshold:
                break
            _, x = degrees.pop()
            if not visit(active & ~stars[x], [i for _, i in degrees], left - 1):
                return False
        return True

    check(visit((1 << len(rows)) - 1, list(range(size)), limit), size, threshold)


def secondary():
    for m, sums, least in ((25, range(34, 37), 4), (28, (39,), 10)):
        for t in sums:
            survive(m, [r for r in combinations(range(m), 3) if sum(r) == t], least)
    for m in range(25, 30):
        for x in range(10, m // 2 + 1):
            N = m - x
            for shift in (0, 1):
                survive(
                    m,
                    [
                        (i, j, N + k)
                        for i, j in combinations(range(N), 2)
                        if (k := (shift - i - j) % N) < x
                    ],
                    4,
                )
    print("PASS exterior triples on secondary paths and splits")


def verify():
    secondary()
    literal()
    finite()


if __name__ == "__main__":
    verify()
