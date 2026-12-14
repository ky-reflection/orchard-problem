"""Second check for deep_cut_80.md, enumerating all heavy counts.

Reuses the independent checker for 96-119. Upper endpoints for the
angular test are obtained by rounding the two quarter requirements.
"""

from collections import Counter
from deep_cut_96_audit import direct, require

# Largest m remaining after the angular and quarter tests.
LAST = {
    71: 58,
    72: 57,
    73: 59,
    74: 58,
    75: 60,
    76: 60,
    77: 62,
    78: 61,
    79: 63,
    80: 63,
    81: 65,
    82: 64,
    83: 66,
    84: 66,
    85: 67,
    86: 67,
    87: 69,
    88: 68,
    89: 70,
    90: 70,
    91: 72,
    92: 71,
    93: 73,
    94: 73,
    95: 75,
}


def verify():
    counts = Counter()
    for n, cap in LAST.items():
        first_quarter = max(70, (4 * n + 18) // 5)
        for k in range(1, n - cap):
            m = n - k
            if m >= first_quarter:
                require(m >= 70 and m >= 4 * k + 14, n, m)
                counts["quarter"] += 1
            else:
                require(m - 1 >= 57 and m < n, n, m)
                direct(n, k, counts)
    return counts


if __name__ == "__main__":
    print("PASS direct angular replay 71-95", dict(verify()))
