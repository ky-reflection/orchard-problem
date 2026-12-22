"""Second checks on residual domains, ordinary degrees, deletions and total costs."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from math import comb

import audit72
import audit_exclusive68
import audit_middle64
import audit_pivots62
import audit_twopath65
import bridge60
import fan_labels_dense_audit as dense
import outer64
import small60
from audit_120 import check


def nonfull():
    checked = 0
    for kind, key, data in audit_pivots62.domains(27):
        for box, j in outer64.corners(data, 35):
            price = 6 * len(box) - 12 * j + 66
            if price + 24 <= 54:
                continue
            check(price <= 42)
            # An extra chain or two deletions already suffice.
            for drop in (None, *box):
                amount = price - 6 * int(drop is not None)
                if amount + 24 <= 54:
                    break
                sub = box - {drop}
                if sum(len(set(col)) for col in zip(*sub)) < j:
                    continue
                degrees = {p: sum(sum(abs(a - b) for a, b in zip(p, q)) == 2 for q in sub)
                           for p in sub}
                if sum(degrees.values()) != 6 * len(sub) - 2 * j:
                    continue
                five = [p for p in sub if degrees[p] == 5]
                if amount + 4 * min(6, len(five)) <= 54:
                    continue
                pivots = tuple(sorted({i for p in five for i in data[p]}))
                check(amount + 4 * audit_pivots62.marks(27, kind, key, pivots) <= 54)
                checked += 1
    print("PASS secondary of size 27, rank and split windows", checked)


def residual():
    for t in (55, 68):
        audit_middle64.minimum(42, [p for p in combinations(range(42), 3) if sum(p) == t], 52)
    for m in (41, 42):
        for N in range((m + 1) // 2, 29):
            for t in range(2):
                rows = [(i, j, N + z) for i in range(N) for z in range(m - N)
                        for j in [(t - i - z) % N] if i < j]
                audit_middle64.minimum(m, rows, 52)
    for t in range(25, 30):
        rows = [p for p in combinations(range(45), 3)
                if (sum(h >= 26 for h in p), sum(p)) in ((1, 60), (3, t + 78))]
        audit_middle64.minimum(45, rows, 90)
    print("PASS direct deletion at 42 and 45", flush=True)


def models():
    for m, (one, pair, limit, whole) in bridge60.ROWS.items():
        found = set()
        for u in range(44, m + 1):
            for x in range(8, u - 3):
                y = u - x
                sizes = Counter(a + b + c for a in range(1, x - 1)
                                for b in range(a + 3, x - 1) for c in range(1, y - 1))
                costly = audit_twopath65.costly(x, y, limit)
                for t in sizes:
                    if t in costly or sizes[t] > one:
                        found.add((x, y, min(t, x + u - 3 - t), sizes[t]))
        expected = {entry for u in range(44, m + 1) for entry in bridge60.expensive(u, limit, one)}
        check(expected == found)
        for x, y, t, v in found:
            alternate = audit_twopath65.incidence(x, y)
            original = dense.completions(x, y)[1]
            check(set(alternate) == set(original))
            for key, row in alternate.items():
                check([2 * value for value in row] == original[key])
        print("PASS interval cuts and AAB partner counts", m, len(found), flush=True)


def secondary(m):
    # Record number, size, full supports, full 22s. Discard the impossible
    # equality only after applying the ordinary nine-point restrictions.
    states = {(0, 0, 0, 0): 0}
    for size, fees in reversed(list(small60.COST.items())):
        for flag, amount in enumerate(fees):
            for (q, total, b, c), value in list(states.items()):
                for k in range(1, 40):
                    r, h = q + k, total + k * size
                    u, v = b + flag * k, c + flag * k * (size == 22)
                    load = min(sum(j // m for j in range(i))
                               + sum(j // (60 - m) for j in range(h - i))
                               for i in range(9 * r + 1))
                    if load > 9 * comb(r, 2) - comb(u, 2) + comb(v, 2):
                        break
                    if m == 42 and (r, h) == (5, 110) and v >= 4:
                        check(load == 90)
                        continue
                    key = r, h, u, v
                    states[key] = max(states.get(key, 0), value + k * amount)
                else:
                    raise ArithmeticError("unbounded multiplicity")
    return max(states.values())


def forward():
    for m, (one, pair, limit, whole) in bridge60.ROWS.items():
        check(secondary(m) == small60.OTHER[m])
        if m != 48:
            U = (3594 - 3 * m * (60 - m)) // 6
            check(audit_exclusive68.prices(m, 31, pair, limit, one)[U] == whole)
    check(audit_exclusive68.prices(42, 31, 145, 336, 146)[221] == 336)
    caps = audit72.labels.capacities(48, 31)
    value = [0] * 154
    weight = [0] * 154
    tails = [[0] * 312 for _ in range(8)]
    for x in range(8, 154):
        j = 6 + sum(c < x for c in caps)
        weight[x] = x + j + 3
        gain = min(408, 6 * x - 12 * j + 66)
        for v in range(x, 154):
            value[v] = max(value[v], value[v - x] + gain)
        row = tails[-1].copy()
        for i in range(weight[x], 312):
            row[i] = max(row[i], row[i - weight[x]] + value[x])
        tails.append(row)
    for a in range(154):
        for b in range(min(a, 159 - a) + 1):
            left = 311 - weight[a] - weight[b]
            if left < 0:
                continue
            least = next((c for c in range(b + 1)
                          if value[a] + value[b] + tails[c][left] > 408), None)
            if least is not None:
                check(least >= 44 and a + b >= 140 and a + b + least >= 202)
    print("PASS forward primary budgets and support multiplicities", flush=True)


@cache
def partners(P):
    pts = [(i, k) for i, x in enumerate(P) for k in range(x)]
    catalog = defaultdict(lambda: [0] * 48)
    for u, v, w in combinations(range(48), 3):
        path, ranks = zip(pts[u], pts[v], pts[w])
        count = catalog[path, sum(ranks)]
        for i in (u, v, w):
            count[i] += 1
    return catalog


@cache
def debt(P, labels):
    tab = partners(P)
    return 12 + sum(max(1, 35 - 2 * sum(row)) for row in zip(*(tab[k] for k in labels)))


def aligned(P):
    # Keep a short oriented gap from the two-equal triple. Clamp the
    # other gaps at 100 and their difference at 50. Complete the triples
    # from the three actual starts, without the signed formulas.
    tab = partners(P)
    high = 1000
    for g in range(P[0], 27):
        for h in range(P[1], 151):
            for k in range(max(P[2], 91 - g - h), 151):
                if min(h, k) > 100 or abs(h - k) > 50:
                    continue
                q = g + h + k
                offsets = (0, g, g + h)
                total = sum(offsets) + 22
                labels = []
                for a in range(3):
                    for b in range(a, 3):
                        for c in range(b, 3):
                            t = (total - offsets[a] - offsets[b] - offsets[c]) % q
                            key = (a, b, c), t
                            if key in tab:
                                labels.append(key)
                high = min(high, debt(P, tuple(labels)))
    check(high >= 170)
    print("PASS aligned path degrees", P, high, flush=True)


if __name__ == "__main__":
    nonfull()
    forward()
    residual()
    models()
    for sizes in sorted(set(permutations((15, 16, 17))) | {(16, 16, 16)}):
        aligned(sizes)
