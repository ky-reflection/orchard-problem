"""Check costly AAB domains by other box, order and ordinary-edge counts."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, isqrt

import audit72 as audit
import audit_excess65
import audit_exclusive68
import audit_population67
import audit_selection63
import audit_sums65
import finish65
import middle60
import triplet65
from audit_120 import check


@cache
def costly(x, y, cap):
    """Cut off an extreme coordinate at a time, down to the grid bound."""
    low = next(
        v for v in range(24, 300)
        if 6 * v - 12 * (1 + isqrt(12 * v - 4)) + 66 > cap
    )
    rows = defaultdict(list)
    for a in range(1, x - 1):
        for b in range(a + 3, x - 1):
            for c in range(1, y - 1):
                rows[a + b + c].append((a, b, c))
    result = set()
    for t, cells in rows.items():
        if len(cells) < low:
            continue
        axes = []
        for col in zip(*cells):
            groups = Counter()
            for i, value in enumerate(col):
                groups[value] += 1 << i
            axes.append([groups[k] for k in range(min(col), max(col) + 1)])
        todo, seen = [(1 << len(cells)) - 1], set()
        while todo:
            mask = todo.pop()
            if mask in seen or mask.bit_count() < low:
                continue
            seen.add(mask)
            width = 0
            for levels in axes:
                lo = next(i for i, w in enumerate(levels) if w & mask)
                hi = next(i for i in reversed(range(len(levels))) if levels[i] & mask)
                width += hi - lo + 1
                todo.extend((mask & ~levels[lo], mask & ~levels[hi]))
            if 6 * mask.bit_count() - 12 * width + 66 > cap:
                result.add(t)
                break
    return result


@cache
def incidence(x, y):
    table = defaultdict(lambda: [0] * (x + y))
    for i, j, k in combinations(range(x + y), 3):
        p = (i >= x) + (j >= x) + (k >= x)
        counts = table[p, i + j + k - p * x]
        for z in (i, j, k):
            counts[z] += 1
    return table


@cache
def requirement(m, x, y, keys):
    rows = incidence(x, y)
    counts = [sum(col) for col in zip(*(rows[k] for k in keys), strict=True)]
    u = x + y
    left = [u - 1 - 2 * c for c in counts]
    if 2 * sum(counts) > 4221 - 3 * m * (65 - m):
        return None
    ell = 65 - u
    if sum(max(0, b - ell) for b in left) > 122:
        return None
    check(sum(left) % 2 == 0)
    free = sum(left) // 2 - 61
    need = max(free, (free + ell * (u - ell + 1) + 2) // 3)
    return need if need <= ell * (u // 2) else None


@cache
def ordinary(x, y, keys):
    # Build the entire graph by looking up completions of each pair.
    pts = [(b, i) for b, side in enumerate((x, y)) for i in range(side)]
    left = {p: set() for p in pts}
    for a, b in combinations(pts, 2):
        if not any(
            (p - a[0] - b[0], t - a[1] - b[1]) in left and
            (p - a[0] - b[0], t - a[1] - b[1]) not in (a, b) for p, t in keys
        ):
            left[a].add(b)
            left[b].add(a)
    debt = {a: len(row) + x + y - 65 for a, row in left.items()}
    V = {a for a in debt if debt[a] > 0}
    while V:
        if sum(debt[a] for a in V) - sum(len(V & left[a]) for a in V) // 2 > 61:
            return True
        V.remove(min(V, key=lambda a: (debt[a] - len(V & left[a]), a)))
    return False


@cache
def divisors(v):
    return {q for q in range(24, v + 1) if v % q == 0}


def residues(row, first):
    # A modulus leaving any nonzero difference exact divides it.
    # If all exact differences are zero, try the literal pattern.
    bins = defaultdict(set)
    literal = set()
    for key, v in row.items():
        if not v:
            literal.add(key)
        for q in divisors(abs(v)):
            if q >= first:
                bins[q].add(key)
    yield None, tuple(sorted(literal))
    for q, others in bins.items():
        yield q, tuple(sorted(literal | others))


@cache
def order(m, u):
    return min(
        max(a, 8 * (((65 - a) * (2 * a - 64) - 61 + 2 * (65 - m) - 1)
                    // (2 * (65 - m))) - 45)
        for a in range(u, m + 1)
    )


def shifts(m, x, y, t, forced=None):
    # Use all literal single-path and one-A sums. No modular scan.
    u, k = x + y, 65 - m
    H = order(m, u)
    table = incidence(x, y)
    candidates = ({forced - t} if forced is not None else
                  {i - t for p, i in table if p == 0} | {t - i for p, i in table if p == 2})
    for g in candidates:
        if -y < g < x:
            continue
        row = {(p, i): i + p * g - (t + g) for p, i in table}
        for q, keys in residues(row, H):
            if q and any((g - a) % q == 0 for a in range(1 - y, x)):
                continue
            target = requirement(m, x, y, keys)
            if target is None:
                continue
            outside = target - (m - u) * (u // 2)
            if q and outside > k * ((q + 45) // 8):
                continue
            A = set(range(x)) | set(range(g, g + y))
            lo, hi = min(A), max(A)
            S = hi - lo
            C, D = sorted((t + g - hi - 2 * lo, 2 * hi + lo - t - g))
            check(S >= 36 and S + 1 - u < min(x, y) - 1 and 0 < C <= D and S + D < H)
            tangents = sum(2 * i + j == t + g for i in A for j in A if i != j)
            chords = max((2 * D + 1) // 5, (S + 19) // 5, (S + 10) // 4)
            check(outside > tangents + k * (chords + S + 1 - u), m, x, y, t, g, q)


def odd_sums(m, x, y, t):
    u, k = x + y, 65 - m
    table = incidence(x, y)
    H = order(m, u)
    A = {(p, i): i - t for p, i in table if p == 1}
    for p, j in table:
        if p != 3:
            continue
        row = A | {(3, i): i - j for b, i in table if b == 3}
        for q, keys in residues(row, max(x, y, (H + 1) // 2)):
            need = requirement(m, x, y, keys)
            if need is None or (q and need > k * ((2 * q + 45) // 8) + (m - u) * (u // 2)):
                continue
            check(ordinary(x, y, keys), m, x, y, keys)
    for q, keys in residues(A, max(x, y) + int(u == m)):
        need = requirement(m, x, y, keys)
        if need is None:
            continue
        check(q and q <= u - 2 and q < 2 * (x - 1) and 2 * q < H)
        cap = q - x + max(a + b for a, b, _ in middle60.options(q, y, 1))
        check(need > k * cap + (m - u) * (u // 2), m, x, y, t, q)


def unmarked():
    # Add every small class first. Then insert up to two arbitrary large
    # classes with the joint size limit, using the unused triple budget.
    one = audit.labels.capacities(52, 34)
    total = 365
    small = [0] * (total + 1)
    profit = [0] * 199
    weight = [0] * 199
    for v in range(8, 199):
        j = 6 + sum(c < v for c in one)
        weight[v] = v + j + 3
        gain = min(576, 6 * v - 12 * j + 66)
        for z in range(v, 199):
            profit[z] = max(profit[z], profit[z - v] + gain)
    tails = [small.copy() for _ in range(8)]
    for v in range(8, 60):
        for a in range(weight[v], total + 1):
            small[a] = max(small[a], small[a - weight[v]] + profit[v])
        tails.append(small.copy())
    for v in range(199):
        bound = max(0, 192 - v)
        for w in range(min(v, bound) + 1):
            room = total - weight[v] - weight[w]
            if room >= 0:
                check(tails[min(59, bound)][room] + profit[v] + profit[w] <= 576, v, w)


def main():
    audit_selection63.rank(65, 48, 52)
    audit_excess65.splits(65, 48, 52)
    for m, (one, two, limit, expected) in finish65.ROWS.items():
        audit_sums65.replay(65, m, 47, 61)
        bad = {
            (x, u - x, t) for u in range(49, m + 1) for x in range(8, u - 3)
            for t in costly(x, u - x, limit)
        }
        check(len(bad) == expected and bad == set(finish65.exceptions(m, limit)))
        if m == 52:
            large = set()
            for x in range(8, 49):
                totals = Counter(
                    i + j + b for i, j in combinations(range(1, x - 1), 2)
                    if j >= i + 3 for b in range(1, 51 - x)
                )
                large.update((x, 52 - x, t) for t, v in totals.items() if v > one)
            check(len(large) == 48)
            bad |= large
            two = 172
        for x, y, t in sorted(bad):
            shifts(m, x, y, t)
            if m > 49:
                odd_sums(m, x, y, t)
        room = (4221 - 3 * m * (65 - m)) // 6
        check(audit_exclusive68.prices(m, 34, two, limit, one)[room] == limit)
        price = limit + 15
        if m == 49:
            check(all(not costly(x, 49 - x, 552) for x in range(8, 46)))
            check(audit_exclusive68.prices(m, 34, 190, 552, one)[room] == 552)
            price = max(price, 552 + 10)
        secondary = audit_population67.packing(65, m, [3, 15, 32, 57, 78])
        gap = 4352 - 61 * (66 - F(96497, 21360)) - price - secondary
        check(gap >= F(1637, 21360))
        print("PASS extreme cuts and divisor enumeration", m, len(bad), "gap", gap)
    unmarked()
    count = 0
    for (x, y), a, b, c in triplet65.path_triples():
        sums = {sum(s): t for s, t, _ in (a, b, c)}
        shifts(52, x, y, sums[1], sums[0])
        count += 1
    check(count == 1012)
    print("PASS forward triple budget and two-path exclusions", count)


if __name__ == "__main__":
    main()
