"""Restrict mark pivots on paths and mixed strips at 62. See pivots62.md."""

from functools import cache
from itertools import combinations, combinations_with_replacement
from math import isqrt

import audit72
import centres62 as centre
import exclusive68 as ex
import middle60
import oval68
from audit_120 import check

# Half units. At 26 this is the light price, with a full circle excepted.
COST = {26: 36, 34: 276, 35: 309, 36: 357}


@cache
def possible(m, t, order):
    if order <= m:
        return False
    triples = sum((sum(u) - t) % order == 0 for u in combinations(range(m), 3))
    return 6 * triples <= min(audit72.path.pure(m), audit72.K(62, m))


def path(m, t, five):
    pivots = {
        z
        for row in five
        for z, a, b in (row, row[::-1])
        if abs(a - b) == 4
    }
    # The flex at t/3 cannot meet a candidate gap. On each side
    # there can be only the flex one third-turn away.
    check(all(3 < abs(3 * z - t) < 2 * (m - 1) - 3 for z in pivots))
    count = 0
    for sign in (-1, 1):
        side = sorted(z for z in pivots if sign * (3 * z - t) > 0)
        if not side:
            continue
        check(len({z % 2 for z in side}) == 1)
        # Two marks force a flex at the intermediate occupied rank.
        pair = any(b - a == 2 and possible(m, t, abs(3 * (a + 1) - t))
                   for a, b in combinations(side, 2))
        count += 1 + int(pair)
    return count


def split(key, five):
    _, n, parity = key
    # The box coordinates sum to zero. The second oval rank is b + parity.
    pivots = {x for x, a, b in five if (b + parity - a) % n in (4, n - 4)}
    return split_windows(n, tuple(sorted(pivots)))


@cache
def split_windows(n, pivots):
    """Sixths of a step distinguish endpoints and open intervals."""
    if len(pivots) <= 1:
        return len(pivots)
    best = 0
    for phase in range(2 * n):
        total = 0
        for f in range(phase, 6 * n, 2 * n):
            left = any(f - 6 <= 6 * x < f for x in pivots)
            right = any(f < 6 * x <= f + 6 for x in pivots)
            # A mark at the flex itself cannot coexist with another
            # at that flex. Otherwise there is at most one on each side.
            if f % 6:
                # On distinct components two opposite assignments to
                # the same interior gap conflict (gaps62.md).
                total += int(left or right)
            else:
                total += max(left + right, int(f // 6 in pivots))
        best = max(best, total)
    return best


def check_box(m, kind, key, cells, mask, j, *, cap=None):
    if cap is None:
        cap = COST[m]
    pts = [p for i, p in enumerate(cells) if mask >> i & 1]
    v = len(pts)
    full = 12 * v - 27 * (j - 9) - 84
    check(full + 36 - 24 <= cap and full + 36 - 27 <= cap)
    for size in (v, v - 1):
        if size < 30 or full - 12 * (v - size) + 36 <= cap:
            continue
        for sel in combinations(pts, size):
            if sum(len(set(col)) for col in zip(*sel)) != j:
                continue
            sites = set(sel)
            degrees = {
                (x, y, z): sum((x + a, y + b, z + c) in sites
                               for a, b, c in centre.boxes.MOVES)
                for x, y, z in sites
            }
            if sum(degrees.values()) != 6 * size - 2 * j:
                continue
            five = [p for p, d in degrees.items() if d == 5]
            raw = full - 12 * (v - size)
            if raw + 6 * min(6, len(five)) <= cap:
                continue
            if kind == "rank":
                check({z for row in sel for z in row} == set(range(1, m - 1)))
                marks = path(m, key, five)
            else:
                check(kind == "split")
                check({p[0] for p in sel} == set(range(1, key[0] - 1)))
                marks = split(key, five)
            check(raw + 6 * marks <= cap, m, kind, key, size, j, five)


def tight(v):
    j = isqrt(12 * v - 4) + 1
    # Up to permutation and translation. A strictly smaller width
    # sum cannot contain v sites. The graphs use all possible edges.
    check(v in (30, 79, 80) and 12 * v > (j - 1) ** 2 + 3)
    count = 0
    for a in range(2, j // 3 + 1):
        for b in range(a, (j - a) // 2 + 1):
            for t in range(j):
                pts = [(x, y, t - x - y) for x in range(a) for y in range(b)
                       if 0 <= t - x - y < j - a - b]
                for sel in combinations(pts, v):
                    d = centre.boxes.degrees(set(sel))
                    if sum(i * u for i, u in d.items()) >= 6 * v - 2 * j:
                        check(d[5] <= 1)
                        count += 1
    check(count > 0)


def several(m, peak):
    _, pair = ex.LIMITS[62, m]
    centre.dense.verify(62, m, 200, pair, 800, m, middle60.chords)
    U = min(audit72.path.pure(m), audit72.K(62, m)) // 6
    all_sites = max(peak, pair, U - 3 * 22)
    check(max(peak, pair) <= all_sites < 120)
    for a, b in combinations_with_replacement(range(30, all_sites - 29), 2):
        if a + b > all_sites:
            continue
        if a + b > peak and centre.boxes.expansion(a) + centre.boxes.expansion(b) > U:
            continue
        amount = centre.grid(a) + centre.grid(b)
        if amount + 36 > COST[m]:
            check(m == 35 and (a, b) in ((30, 79), (30, 80)))
            check(amount + 36 - 27 <= COST[m] and amount + 12 <= COST[m])
    for sizes in combinations_with_replacement(range(30, all_sites - 59), 3):
        if sum(sizes) <= all_sites:
            check(sum(map(centre.grid, sizes)) + 36 <= COST[m])


def verify():
    check(audit72.path.circle(62) == 32)
    for v in (30, 79, 80):
        tight(v)
    for m, cap in COST.items():
        # A shorter circle, or a model using fewer than m originals.
        prev = max(centre.COST[min(m - 1, 33)])
        check(prev <= cap)
        if m != 26:
            check(max(COST[k] for k in COST if k < m) <= cap)
        if m in (34, 36):
            col = audit72.labels.PRICES.index(54)
            check(oval68.pair(62, m)[col] + 16 * 18 <= 8 * cap)
        peak = 100  # Includes all circles through size 32.
        tests = 0
        for kind, key, cells in centre.boxes.domains(m):
            if kind in ("pair", "circle") or len(cells) < 30:
                continue
            peak = max(peak, len(cells))
            for mask, j in centre.choices(cells, cap, 6):
                check_box(m, kind, key, cells, mask, j)
                tests += 1
        if m != 26:
            several(m, peak)
        print("PASS restricted pivots", m, "half units", cap, "boxes", tests)


if __name__ == "__main__":
    verify()
