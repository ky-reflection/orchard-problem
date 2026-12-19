"""Two path selections with an AAB triple. See twopath65.md."""

from collections import defaultdict
from functools import cache
from itertools import combinations

import audit72 as audit
import fan_labels_dense_audit as dense
import middle60
import selection63
from audit_120 import check


@cache
def triples(x, y):
    groups = defaultdict(list)
    for a, b, c in combinations(range(x + y), 3):
        p = int(a >= x) + int(b >= x) + int(c >= x)
        groups[p, a + b + c - p * x].append((a, b, c))
    return groups


@cache
def ordinary(n, x, y, keys):
    u = x + y
    # Bits of the selected partners with no internal completion.
    left = [(1 << u) - 1 - (1 << i) for i in range(u)]
    rows = triples(x, y)
    for key in keys:
        for a, b, c in rows[key]:
            for i, j in combinations((a, b, c), 2):
                check((left[i] >> j) & 1)
                left[i] -= 1 << j
                left[j] -= 1 << i
    debt = [max(0, row.bit_count() - (n - u)) for row in left]
    active = [i for i in range(u) if debt[i]]
    mask = sum(1 << i for i in active)
    # Select just the required incidences. A duplicated edge uses a
    # unit at both ends, each limited by the available active partners.
    gain = sum(min((left[i] & mask).bit_count(), debt[i]) for i in active)
    bound = sum(debt) - gain // 2
    # Every subset gives a valid bound, regardless of the peeling order.
    while active:
        score = sum(2 * debt[i] - (left[i] & mask).bit_count() for i in active)
        bound = max(bound, score // 2)
        v = max(active, key=lambda i: (left[i] & mask).bit_count() - debt[i])
        mask ^= 1 << v
        active.remove(v)
    return bound


@cache
def span(n, m, x, y, t, g):
    """Selected ranks in one interval with a few holes. None if inapplicable."""
    u, k = x + y, n - m
    low = min(0, g)
    used = set(range(-low, x - low)) | set(range(g - low, g + y - low))
    check(len(used) == u)
    S = max(used)
    holes = S + 1 - u
    if S + 1 < 37 or holes >= min(x, y) - 1:
        return None
    total = t + g - 3 * low
    if 2 * total > 3 * S:
        used = {S - i for i in used}
        total = 3 * S - total
    if total <= S or dense.lower_order(n, m, u) <= 3 * S - total:
        return None
    d = 2 * S - total
    tangents = sum(total - 2 * i in used and total != 3 * i for i in used)
    cap = max((2 * d + 1) // 5, (S + 19) // 5, (S + 10) // 4)
    return k * (cap + holes) + tangents + (m - u) * (u // 2)


@cache
def general(n, m, x, y, keys):
    """Simple necessary conditions. Return the selection demand or None."""
    rows = dense.completions(x, y)[1]
    degree = list(map(sum, zip(*(rows[key] for key in keys), strict=True)))
    u = x + y
    check(len(degree) == u and sum(degree) % 6 == 0)
    if sum(degree) > audit.K(n, m):
        return None
    need = selection63.need(n, u, sum(degree) // 6)
    if need > (n - u) * (u // 2):
        return None
    parity = int(n % 2 == 0)
    cost = sum(max(parity, 2 * u - n - 1 - v) for v in degree) + (n - u) * parity
    if cost > 2 * audit.defect(n):
        return None
    return need


def patterns(n, m, x, y, t, other=None, *, even_only=False):
    """All possible internal rank sums given an AAB sum t.

    Optionally require an additional sum (p, j) with p != 1.
    In each loop the last modulus covers larger and infinite orders.
    """
    u = x + y
    check(24 <= u <= m < n and min(x, y) >= 4)
    H = dense.lower_order(n, m, u)
    tab = dense.completions(x, y)[1]
    check((1, t) in tab)
    if other is not None:
        check(other in tab and other[0] != 1 and not even_only)
    shifts = {
        (t - j) * (p - 1) for p, j in tab
        if p in (0, 2) and (other is None or other[0] == 3 or (p, j) == other)
    }
    for g in sorted(shifts):
        if -y < g < x:
            continue
        values = {key: key[1] - t + (key[0] - 1) * g for key in tab}
        stop = max(H, abs(g) + max(x, y) + 1, 1 + max(map(abs, values.values())))
        for q in range(H, stop + 1):
            if g % q < x or (-g) % q < y:
                continue
            keys = tuple(key for key, v in values.items() if v % q == 0)
            if other is None or other in keys:
                yield "shift", q, q if q < stop else None, g, keys
    if even_only or (other is not None and other[0] in (0, 2)):
        return
    # No AAA or ABB. If BBB occurs then twice the origin difference
    # belongs to the step subgroup, so the closed group has size <= 2q.
    start = max(x, y, (H + 1) // 2)
    for p, j in tab:
        if p != 3 or (other is not None and (p, j) != other):
            continue
        values = {
            key: key[1] - (t if key[0] == 1 else j) for key in tab if key[0] % 2
        }
        stop = max(start, 1 + max(map(abs, values.values())))
        for q in range(start, stop + 1):
            keys = tuple(key for key, v in values.items() if v % q == 0)
            yield "BBB", q, 2 * q if q < stop else None, 0, keys
    if other is not None:
        return
    # Only AAB occurs. A full period cannot be a path with no spare.
    for q in range(max(x, y) + int(m == u), 2 * x + y + 1):
        keys = tuple((p, j) for p, j in tab if p == 1 and (j - t) % q == 0)
        yield "AAB", q, None, 0, keys


def survivors(n, m, x, y, t, other=None, *, even_only=False):
    u, k = x + y, n - m
    H = dense.lower_order(n, m, u)
    spare = (m - u) * (u // 2)
    for kind, q, grid, g, keys in patterns(n, m, x, y, t, other, even_only=even_only):
        need = general(n, m, x, y, keys)
        if need is None:
            continue
        if grid and need > spare + k * ((grid + 45) // 8):
            continue
        if kind == "shift":
            cap = span(n, m, x, y, t, g)
            if cap is not None and need > cap:
                continue
        if kind == "AAB" and q < u - 1 and q < 2 * (x - 1) and 2 * q < H:
            # The repeated path lies on an oval of period q. Delete
            # mixed chords using an absent oval rank as third root.
            if need > spare + k * (q - x + middle60.chords(q, y, 1)):
                continue
        if kind == "BBB" and ordinary(n, x, y, keys) > audit.defect(n):
            continue
        yield kind, q, g, keys, need


def exclude(n, m, x, y, t, other=None, *, even_only=False):
    first = next(survivors(n, m, x, y, t, other, even_only=even_only), None)
    check(first is None, n, m, x, y, t, other, first)
