"""Complete the conditional 62-point comparison. See finish62.md."""

from collections import Counter
from fractions import Fraction
from itertools import combinations

import abc62
import classes62
import fan_labels_dense_audit as dense
import pencils62
import slope62 as s
import sums65
import twopath65
from audit_120 import check
from pair_profile import sites


def shifted(m, x, y, t, q, g, need):
    u, k = x + y, 62 - m
    spare = m - u
    if q <= max(abs(i - t + (p - 1) * g) for p, i in dense.completions(x, y)[1]):
        used = {i % q for i in range(x)} | {(i + g) % q for i in range(y)}
        check(len(used) == u)
        total = t + g
        tangents = sum(
            (total - 2 * i) % q in used and (total - 3 * i) % q != 0 for i in used
        )
        counts = Counter((total - i - j) % q for i, j in combinations(used, 2))
        extra = sorted((v for i, v in counts.items() if i not in used), reverse=True)
        check((k * (q + 39) + tangents) // 8 + sum(extra[:spare]) < need)
        return "wrapped"

    low = min(0, g)
    used = set(range(-low, x - low)) | set(range(g - low, g + y - low))
    S, total = max(used), t + g - 3 * low
    check(len(used) == u and S + 1 - u < min(x, y) - 1)
    if 2 * total > 3 * S:
        used = {S - i for i in used}
        total = 3 * S - total
    marks = (need - spare * (u // 2) + k - 1) // k
    first = max(dense.lower_order(62, m, u), 8 * marks - 45)
    check(S < total and 3 * S - total < first)
    tangents = sum(total - 2 * i in used and total != 3 * i for i in used)
    pairs = Counter(total - i - j for i, j in combinations(used, 2))
    holes = sum(min(k, pairs[i]) for i in range(S + 1) if i not in used)
    extra = 0
    for order in range(first, max(first, 2 * S + 1) + 1):
        counts = Counter((total - i - j) % order for i, j in combinations(used, 2))
        fees = [max(0, v - k * (i <= S)) for i, v in counts.items() if i not in used]
        extra = max(extra, sum(sorted(fees, reverse=True)[:spare]))
    paid = sums65.shared(total - S, 2 * S - total, k) + tangents + holes + extra
    check(paid < need, m, x, y, t, g, need, paid)
    return "literal"


def marks47(t, j, q):
    check(q >= 38 and ((t == 34 and j == 31) or (t == 35 and 28 <= j <= 32)))
    check({i for i in range(1, 20) if (3 * i - j) % q == 0} <= {10})
    for box, J in s.outer64.corners(sites(26, 21, 1, t), 132):
        marks = 3 if t == 34 else 2
        if s.price(len(box), J) + 96 * marks <= 6634:
            continue
        check((t, len(box), J) == (34, 157, 48))
        check(s.price(156, J) + 288 <= 6634 and s.price(157, J + 1) + 288 <= 6634)
        check(s.price(157, J) + 192 <= 6634 and s.prev.induced(26, box)[0] == J)
        for a, b, h in box:
            if (
                b - a == 4
                and sum((a + i, b + r, h + w) in box for i, r, w in s.c.boxes.MOVES)
                == 5
            ):
                check(4 <= h <= 16)


def repeated(m, limit):
    tally = Counter()
    check(max(s.grid(v) for v in range(21, 132)) + 576 <= limit)
    for u in range(46, m + 1):
        for x in range(8, u - 3):
            y = u - x
            for t, v in dense.windows(x, y).items():
                if 2 * t > x + u - 3 or v < 132:
                    continue
                if v <= 160 and s.fits_aab(x, y, t, limit):
                    continue
                tally["tests"] += 1
                for kind, q, g, keys, need in twopath65.survivors(62, m, x, y, t):
                    if kind == "shift":
                        tally[shifted(m, x, y, t, q, g, need)] += 1
                    elif kind == "AAB":
                        check(q == x and q < min(u - 1, 2 * (x - 1)))
                        check(2 * q < dense.lower_order(62, m, u))
                        check(
                            (62 - m) * s.ex.middle60.chords(q, y, 1)
                            + (m - u) * (q // 2)
                            < need
                        )
                        tally["oval"] += 1
                    else:
                        check(kind == "BBB" and len(keys) == 2 and q >= 35)
                        j = keys[1][1]
                        check(set(keys) == {(1, t), (3, j)})
                        check(
                            q
                            > max(
                                abs(r - (t if p == 1 else j))
                                for p, r in dense.completions(x, y)[1]
                                if p % 2
                            )
                        )
                        if u == 46:
                            lo, hi, top = pencils62.CASES[x, t]
                            check(lo <= j <= hi and m <= top)
                            check(need == pencils62.counts(x, t, j)[0])
                            # The representative modulus need only stabilize
                            # distinct triples. Also exclude wrapped tangencies.
                            last = max(t, 2 * x + y - 3 - t, j, 3 * (y - 1) - j)
                            check(
                                (62 - m) * ((2 * last + 45) // 8) + (m - u) * 23 < need
                            )
                            tally["pencil"] += 1
                        else:
                            check((m, x, y, limit) == (47, 26, 21, 6634) and v <= 160)
                            marks47(t, j, q)
                            tally["marks"] += 1
    print("PASS repeated", m, dict(tally), flush=True)


def verify():
    abc62.verify()
    pencils62.separated()
    pencils62.compact()
    demand = s.demand()
    for m, (limit, _) in classes62.ROWS.items():
        check(not any(s.ex.audit.path.full(62, m)))
        for N in range(21, 26):
            check(not s.prev.tracks68.closed(m, 42, N, 62))
        for x in range(23, m // 2 + 1):
            for N in range(x, m - x + 1):
                check(not s.prev.tracks68.closed(m, x + N, N, 62))
                check(N * (N - (62 - N - x) - 1) > 116)
        check(max(dense.separate(min(N + 1, m - N)) for N in range(4, m)) <= 110)
        if m < 49:
            s.abc(m, limit)
        repeated(m, limit)
        classes62.Prices(m).several()
        secondary = s.packed(m, last=71 - m)
        check(limit + secondary == 7130)
        gap = demand - Fraction(limit + secondary, 16)
        check(gap > 0)
        print("PASS largest", m, "at 62", limit, secondary, gap, flush=True)


if __name__ == "__main__":
    verify()
