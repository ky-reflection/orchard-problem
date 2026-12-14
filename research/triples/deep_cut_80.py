"""Angular fibres down to size 71. See deep_cut_80.md.

Same criteria as deep_cut_96.py. Include all m<70 above the first excluded
size, even when m >= 4*k+14.
"""

from collections import Counter

from deep_cut_96 import Region, check

FIRST_N = 71
FIRST = (
    59,
    58,
    60,
    59,
    61,
    61,
    63,
    62,
    64,
    64,
    66,
    65,
    67,
    67,
    68,
    68,
    70,
    69,
    71,
    71,
    73,
    72,
    74,
    74,
    76,
)


def first(n):
    """First excluded smooth size. The quarter theorem handles the tail."""
    if not FIRST_N <= n < FIRST_N + len(FIRST):
        raise ValueError(n)
    return FIRST[n - FIRST_N]


def run():
    counts = Counter()
    for n, lower in enumerate(FIRST, FIRST_N):
        for m in range(lower, n):
            k = n - m
            if m >= 70 and m >= 4 * k + 14:
                counts["quarter"] += 1
                continue
            check(m - 1 > 36, n, m)
            if m >= 4 * k + 14:
                counts["below 70 above quarter ratio"] += 1
            Region(n, m, counts).run()
    # In particular no nonclosed even-order exceptional grid is required.
    check(not counts["equal"], counts)
    return counts


if __name__ == "__main__":
    print("PASS angular fibres 71-95", dict(run()))
