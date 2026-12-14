"""Independent boundary check by peeling extreme rows and testing edge directions."""

from fractions import Fraction
from itertools import combinations, islice, product
from math import comb

from audit_120 import check
from audit_compact60 import domains, load
from polyfan_side_audit import read


def ears():
    # Quarter units left per incidence after reserving a possible
    # opposite mark at a short or medium run. Long runs use the m11 rule.
    remaining = {3: 26 - 2 - 10, 4: 26 - 15 + 5 - 10, 5: 26 - 26 + 6}
    for r, t in product(range(3, 6), range(3)):
        if r - t < 2:
            continue
        for left, right in product(range(2, 6), repeat=2):
            due = sum(
                3 for s in (left, right) if sorted((r - t, s)) in ([3, 3], [3, 4])
            )
            if t:
                check(t * remaining[r] >= due)
            else:
                check(
                    due
                    == 3 * sum(min(r, s) == 3 and max(r, s) < 5 for s in (left, right))
                )


def boxes(rows):
    seen = set()
    todo = [frozenset(rows)]
    while todo:
        box = todo.pop()
        if box in seen or len(box) < 30:
            continue
        seen.add(box)
        width = 0
        for i, col in enumerate(zip(*box)):
            lo, hi = min(col), max(col)
            width += hi - lo + 1
            for z in (lo, hi):
                if len(col) - col.count(z) >= 30:
                    todo.append(frozenset(p for p in box if p[i] != z))
        yield tuple(box), width


def test(box, width, marks, limit, peaks=None, report=None):
    # Bit masks of all unit neighbours. Read the two potential triangle
    # apices as intersections of these masks, even after site deletions.
    n = len(box)
    adj = [0] * n
    for a, b in combinations(range(n), 2):
        if sum(abs(x - y) for x, y in zip(box[a], box[b])) == 2:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
    levels = [
        sum(1 << i for i, x in enumerate(col) if x == t)
        for col in zip(*box)
        for t in range(min(col), max(col) + 1)
    ]
    if not all(levels):
        return 0
    top = 0
    for size in range(n, 29, -1):
        if 24 * size - 54 * (width - 9) - 168 + 10 * marks <= limit:
            break
        for gone in combinations(range(n), n - size):
            keep = (1 << n) - 1 - sum(1 << i for i in gone)
            if any(not row & keep for row in levels):
                continue
            degree = [
                (a & keep).bit_count() if keep >> i & 1 else 0
                for i, a in enumerate(adj)
            ]
            chains = 3 * size - sum(degree) // 2
            vertices = [i for i, d in enumerate(degree) if d in (3, 4)]
            amount = (
                24 * size - 54 * (chains - 9) - 168 + 10 * min(marks, degree.count(5))
            )
            if amount <= limit:
                continue
            for a, b in combinations(vertices, 2):
                if (
                    degree[a] + degree[b] <= 7
                    and adj[a] >> b & 1
                    and (adj[a] & adj[b] & keep).bit_count() == 1
                ):
                    amount -= 3
            if amount > limit and report is not None:
                report(frozenset(p for j, p in enumerate(box) if keep >> j & 1))
            elif amount > limit:
                check(peaks is not None and amount == 132 and degree.count(5) == 6)
                peaks.add(frozenset(p for j, p in enumerate(box) if keep >> j & 1))
            top = max(top, amount)
    return top


def scan(m):
    bounds = {24: (0, 0), 25: (8, 22), 26: (40, 54)}[m]
    peaks = [0, 0]
    for kind, rows in domains(m):
        full = kind == "circle"
        marks = {24: 3, 25: 4, 26: 3}[m] if full else 6
        limit = bounds[full]
        for box, width in boxes(rows):
            total = len(box)
            if kind == "mixed":
                total = min(total, (m // 2) * (m // 2 - 5) // 2)
            if 24 * total - 54 * (width - 9) - 168 + 10 * marks <= limit:
                continue
            check(kind != "mixed")
            peaks[full] = max(peaks[full], test(box, width, marks, limit))
    check(tuple(peaks) == bounds, m, peaks)
    print("PASS peeled boundary", m, peaks, flush=True)


def nine():
    # Count unordered pairs whose distinct completion lies in the subset.
    import numpy as np

    rows = iter(combinations(range(27), 9))
    profiles = set()
    count = 0
    while block := list(islice(rows, 60000)):
        a = np.array(block, dtype=np.int32).T
        bits = sum(1 << x for x in a)
        complete = sum(((bits >> ((-x - y) % 27)) & 1) for x, y in combinations(a, 2))
        tangent = sum(((bits >> ((-2 * x) % 27)) & 1) * (x % 9 != 0) for x in a)
        triples = (complete - tangent) // 3
        count += len(block)
        for i in np.flatnonzero((complete + tangent >= 36) | (triples >= 9)):
            row = block[i]
            lines = [s for s in combinations(row, 3) if sum(s) % 27 == 0]
            hits = 0
            for t in lines:
                a0, b0, c0 = t
                gaps = [b0 - a0, c0 - b0, 27 + a0 - c0]
                if min(gaps) >= 3 and all(
                    abs(x - y) <= 12 for x, y in combinations(gaps, 2)
                ):
                    hits += 1
            near = 0
            if len(lines) == 9:
                for x in row:
                    orbit = [
                        sum(y != x and (x + 2 * y) % 54 in (d, 54 - d) for y in row)
                        for d in range(28)
                    ]
                    lengths = [w for w in orbit if w]
                    check(sorted(lengths) == [1, 1, 2, 2, 2])
                    near += any(
                        u == v == 1 for u, v in zip(lengths, lengths[1:] + lengths[:1])
                    )
            strong = bool(complete[i] + tangent[i] >= 36)
            if strong:
                check(len({x % 3 for x in row}) == 1)
            profiles.add((len(lines), near, hits, strong))
    check(count == comb(27, 9))
    for t, k, h, big in profiles:
        if big:
            check(all(h + u > t for v, near, u, _ in profiles if (t, k) == (v, near)))
    check(sum(big for _, _, _, big in profiles) == 2)
    print("PASS independent 27-circle comparison", count, sorted(profiles))


def large_boxes():
    # At the unique possible excess recover the peak by the inverse
    # label map. Zero sum is the first circle generated at support 27.
    peaks = set()
    for index, (kind, rows) in enumerate(domains(27)):
        for box, width in boxes(rows):
            if 24 * len(box) - 54 * (width - 9) - 168 + 60 <= 128:
                continue
            amount = test(box, width, 6, 128, peaks)
            if amount > 128:
                check(index == 0 and kind == "circle")
    check(len(peaks) == 1)
    pts = peaks.pop()
    check(len(pts) == 52 and all(max(map(abs, p)) <= 4 for p in pts))
    print("PASS independent 52-site shape")


def packing(n):
    # Add ordinary and full rows in arbitrary order. Balance all points
    # after each addition, with an intersection deduction for full pairs.
    cols, den, t = read("boundary60.csv")
    check(cols == [(54, 5)])
    defect = {60: 54, 62: 58, 64: 60, 65: 61}[n]
    goal = (
        n * (n - 1)
        - 2 * defect
        - Fraction(t["X"][0] * defect + t["E"][0] * (4 * defect - 12), den[0])
    )
    deduction = {60: 3, 62: 3, 64: 3, 65: 1}[n]
    for refined in (False, True):
        types = {
            60: [(26, 40, 54), (25, 8, 22)],
            62: [(25, 8, 22)],
            64: [(27, 82, 132), (26, 54, 54), (25, 22, 22)],
            65: [(27, 128, 132), (26, 54, 54), (25, 22, 22)],
        }[n]
        states = {(0, 0, 27): 0}
        best = 0
        for count in range(1, n * (n - 1) // 180 + 1):
            nxt = {}
            for (size, full, last), val in states.items():
                for m, low, high in types:
                    if m > last:
                        continue
                    for y in (0, 1):
                        h, b = size + m, full + y * (high > low)
                        loss = deduction * comb(b, 2) if refined else 0
                        if load(n, h) + loss > 9 * comb(count, 2):
                            continue
                        fee = val + (high if y else low)
                        nxt[h, b, m] = max(fee, nxt.get((h, b, m), 0))
                        best = max(best, fee)
            states = nxt
        check(best < 4 * (goal + (70 if n == 64 else 20) * (1 - refined)))
        print("PASS forward boundary packing", n, refined, Fraction(best, 4), goal)


if __name__ == "__main__":
    ears()
    for m in (24, 25, 26):
        scan(m)
    large_boxes()
    nine()
    for n in (60, 62, 65):
        packing(n)
