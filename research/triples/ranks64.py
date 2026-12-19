"""Remove pairs with occupied third ranks before charging pencils. See outer64.md."""

from collections import Counter
from itertools import combinations

import audit_segment
import fan_labels_dense_audit as dense
import near64
import selection63 as sel
import sums65
from audit_120 import check


def tangents(s, t, q):
    return sum((t - 2 * i) % q < s and (t - 2 * i) % q != i for i in range(s))


def goal(n, s, t, q):
    counts = audit_segment.triples(s)
    return sel.need(n, s, sum(counts[z] for z in range(t % q, 3 * s - 2, q)))


def long_path(m):
    s, n = 46, 64
    k, H = n - m, dense.lower_order(n, m, s)
    check(sel.need(n, s, 0) > (n - s) * (s // 2))
    # A literal sum with three distinct ranks is at least three.
    for t in range(3, 59):
        for q in range(H, 137):
            if near64.debts(n, s, t, q) <= 120:
                check(q < 136)
                smooth = sum(sel.spare(s, t, q)[:m - s])
                bound = (k * (q + 39) + tangents(s, t, q)) // 8
                check(goal(n, s, t, q) > smooth + bound, m, t, q)
    return sums65.segments(n, m, s, 59)


def segment(n, m, s, t):
    """One reflected literal sum. Allow other sums congruent to it."""
    S, k = s - 1, n - m
    c, d = t - S, 2 * S - t
    H = dense.lower_order(n, m, s)
    check(0 < c <= d and H > S and 0 < m - s)
    tests = 0
    margin = 10**6
    for q in range(H, max(H, 2 * S) + 1):
        # For q < 2S, the period is q. Discard third lifts in the
        # selection even when there is only one literal triple sum.
        order = q if q < 2 * S else 0

        def price(extra):
            low = tuple(h for h in range(1, c) if (S + h) % q < s or (S + h) % q in extra)
            high = tuple(h for h in range(1, d) if (-h) % q < s or (-h) % q in extra)
            return sums65.shared(c, d, k, order, low, high)

        target = goal(n, s, t, q) - tangents(s, t, q)
        amount = target - price(())
        counts = Counter((t - i - j) % q for i, j in combinations(range(s), 2))
        gains = sorted(((v, j) for j, v in counts.items() if j >= s), reverse=True)
        check(sum(v for v, _ in gains[:m - s - 1]) < amount, m, s, t, q)
        for extra in near64.choices(gains, m - s, amount):
            loss = target - sum(counts[j] for j in extra) - price(extra)
            check(loss > 0, m, s, t, q, extra, loss)
            tests += 1
            margin = min(margin, loss)
    return tests, margin


def verify(m):
    print("PASS path at 46", m, long_path(m))
    rows = [segment(64, m, 45, t) for t in range(62, 67)]
    print("PASS occupied completions at 45", m, rows)


if __name__ == "__main__":
    for size in (47, 48):
        verify(size)
