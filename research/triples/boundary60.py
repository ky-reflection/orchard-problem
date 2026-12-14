"""Charge consecutive boundary degrees. See boundary60.md and pencil64.md."""

import argparse
from fractions import Fraction as F
from functools import cache, partial
from itertools import combinations
from math import comb, isqrt
from pathlib import Path

import circle68
import compact60 as base
from audit_120 import check
from side_boxes_audit import masks

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = ((54, 5),)
LIMITS = {60: 26, 62: 25, 65: 27}
# Quarter units. Last column for a full single circle only.
CAPS = {24: (0, 0), 25: (8, 22), 26: (40, 54)}


def rows():
    # In sixteenths. At a single flag the two endpoint runs can be
    # read at the opposite R vertex. Restore part of the ear deductions.
    for name, data, c, s in base.rim.rows():
        if name.startswith("R "):
            _, _, _, flags, marks, *_ = name.split()

            def run(i):
                if marks[i] == "4":
                    return 2
                if marks[i] == "5":
                    return 4
                check(marks[i] == "1")
                return 5 if flags[i - 1] == flags[i] == "1" else 3

            for i, flag in enumerate(flags):
                if flag == "1":
                    ends = tuple(sorted((run(i), run((i + 1) % 6))))
                    c += {(3, 3): 12, (3, 4): 12, (2, 4): 20, (2, 5): 24}.get(ends, 0)
        yield name, data, c, s


def shapes(box, J, marks, cap, peak=False, record=None):
    # Only the exact projection intervals of the selected sites matter.
    if sum(len(set(col)) for col in zip(*box)) != J:
        return
    neighbors = {
        p: {tuple(x + y for x, y in zip(p, d)) for d in base.boxes.MOVES} for p in box
    }
    for v in range(len(box), 29, -1):
        if 24 * v - 54 * (J - 9) - 168 + 10 * marks <= cap:
            break
        for selected in combinations(box, v):
            if v < len(box) and sum(len(set(col)) for col in zip(*selected)) != J:
                continue
            sites = set(selected)
            adj = {p: neighbors[p] & sites for p in selected}
            E = sum(map(len, adj.values())) // 2
            j = 3 * v - E
            check(j >= J)
            raw = 24 * v - 54 * (j - 9) - 168
            if raw + 10 * marks <= cap:
                continue
            degree = {p: len(q) for p, q in adj.items()}
            five = sum(d == 5 for d in degree.values())
            boundary = sum(
                1
                for p in selected
                if degree[p] == 3
                for q in adj[p]
                if (degree[q] == 4 or (degree[q] == 3 and p < q))
                and len(adj[p] & adj[q]) == 1
            )
            # Removing an edge changes only two degrees. At most seven
            # previously counted edges meet the two endpoints.
            check(2 * 10 + 7 * 3 < 54)
            charge = raw + 10 * min(marks, five) - 3 * boundary
            if record is not None and charge > cap:
                record(sites)
            if charge > (128 if record is not None else cap):
                check(
                    peak and (charge, v, j, five, boundary) == (132, 52, 27, 6, 12),
                    charge,
                    v,
                    j,
                    five,
                    boundary,
                )
                check(all(max(map(abs, p)) <= 4 for p in selected))
                check(132 - (54 - 20 - 21) <= 128)

            yield charge


def scan(m, report=None):
    check(report is None or m == 27)
    limit27 = 82 if report is not None else 128
    best = [0, 0]
    for kind, z, cells in base.boxes.domains(m):
        if len(cells) < 30 or kind == "pair":
            continue  # Already nonpositive at the old price.
        full = kind == "circle" and z[0] == m
        if kind == "circle":
            if z[1] >= 3:
                continue  # Translate the indices to a sum in {0,1,2}.
            if z[0] < 24:
                continue
        cap = limit27 if m == 27 else CAPS[m][full]
        marks = {24: 3, 25: 4, 26: 3, 27: 6}[z[0]] if kind == "circle" else 6
        A, B, C = (
            [t for t in masks(col) if t[1].bit_count() >= 30] for col in zip(*cells)
        )
        for a, X in A:
            for b, Y in B:
                if (X & Y).bit_count() < 30:
                    continue
                for c, Z in C:
                    mask = X & Y & Z
                    J = a + b + c
                    v = mask.bit_count()
                    if v < 30 or 24 * v - 54 * (J - 9) - 168 + 10 * marks <= cap:
                        continue
                    box = [p for i, p in enumerate(cells) if mask >> i & 1]
                    peak = full and z == (27, 0)
                    record = None if report is None else partial(report, kind, z)
                    best[full] = max(
                        best[full],
                        max(shapes(box, J, marks, cap, peak, record), default=0),
                    )
    if m == 27:
        check(best[0] <= limit27 and best[1] == 132)
    else:
        check(tuple(best) == CAPS[m], m, best)
    print("PASS boundary quarter units", m, best, flush=True)


@cache
def local():
    base.local()
    base.side.audit(rows, TABLE, COLUMNS)
    den, t = base.side.read(TABLE, COLUMNS)
    d = den[0]
    x, e, a = (F(t[k][0], d) for k in ("X", "E", "A"))
    # Reserve 80 for (60,27), covering the 70 needed at (64,27).
    for r in range(4, 14):
        limit = r * (89 - r) // 2
        spare = (x + 4 * e) * comb(r, 2) + 4 * e * (r - 3) - 2 * r * a - 80
        check(spare > 0)
        for v in range(8, limit + 1):
            j = min(h + (2 * v + h - 1) // h for h in range(2, r - 1))
            check(4 * v * spare > limit * max(0, 24 * v - 54 * (j - 9) - 168))
    for m in (24, 25, 26):
        for r in [0, 1] if m == 24 else [0]:
            possible = [
                (x, y)
                for x in range(m)
                for y in range(m)
                if (x + 2 * y - r) % m == 0
                and (3 * x - r + 3) % m <= 6
                and (x - y) % m not in (0, 1, m - 1)
            ]
            check(len(possible) <= {24: 3, 25: 4, 26: 3}[m], m, r, possible)
        scan(m)
    circle68.circles()
    for m in (25, 26):
        for k in (7, 8):
            check(circle68.shared(m, 0, k, comb(k, 2))[0] < comb(k, 2))
    return x, e


def load(n, H):
    return sum(i // n for i in range(H))


def multiple():
    check(
        base.audit.path.pure(27) // 6 == 109
        and base.audit.labels.capacities(27, 27)[-1] == 64
    )
    # Three in one class exceed 64. Two in one plus another class
    # need at least 60+52 nominal triples. For two, sum of sizes <=65.
    check(60 + base.boxes.expansion(30) > 109 and 109 - 2 * (19 + 3) == 65)
    for v in range(30, 36):
        for w in range(30, 66 - v):
            j = sum(isqrt(12 * z - 4) + 1 for z in (v, w))
            check(24 * (v + w) - 54 * (j - 18) - 336 + 60 <= 128)


def close_rays(row):
    count = 0
    for x in row:
        rays = []
        for y in row:
            if x != y:
                d = (x + 2 * y) % 54
                rays.append(min(d, 54 - d))
        ranks = sorted(set(rays))
        check(len(ranks) == 5)
        a, b = [i for i, t in enumerate(ranks) if rays.count(t) == 1]
        count += b - a in (1, 4)
    return count


def nine():
    # Every peak contains the same 52 sites, in the normalized sum-zero grid.
    core = set()
    for a, b, c in combinations(range(27), 3):
        gaps = (b - a, c - b, 27 + a - c)
        if (a + b + c) % 27 == 0 and min(gaps) >= 3 and max(gaps) - min(gaps) <= 12:
            core.add((a, b, c))
    check(len(core) == 52)
    peak, rows = circle68.shared(27, 0, 9, 27)
    check(peak == 45)
    heavy = set()
    for row in rows:
        triples = {t for t in combinations(row, 3) if sum(t) % 27 == 0}
        T = len(triples)
        B = sum((-2 * x) % 27 in row and 3 * x % 27 != 0 for x in row)
        hits = len(triples & core)
        if 3 * T + 2 * B >= 36:
            heavy.add(row)
            check((T, hits) in ((10, 7), (9, 6)))
            if T == 9:
                check(close_rays(row) == 6)
        if T == 10:
            check(hits >= 4)
        if T == 9 and close_rays(row) == 6:
            check(hits >= 4)
    check(heavy == {tuple(range(i, 27, 3)) for i in range(3)})
    print("PASS nine at 27", len(rows), len(heavy))


def verify27(need):
    multiple()
    scan(27)
    nine()
    # Sorted prefixes, including any smaller rows of positive charge.
    qmax = 65 * 64 // 180 + 1
    gross = net = 0
    exceptional = set()
    for a in range(qmax):
        for b in range(qmax - a):
            for c in range(qmax - a - b):
                sizes = [27] * a + [26] * b + [25] * c
                if any(
                    load(65, sum(sizes[:q])) > 9 * comb(q, 2)
                    for q in range(1, len(sizes) + 1)
                ):
                    continue
                cost = 33 * a + F(27 * b + 11 * c, 2)
                gross = max(gross, cost)
                if cost >= need:
                    exceptional.add((a, b, c))
                    check(load(65, sum(sizes)) == 9 * comb(len(sizes), 2))
                for peaks in range(a + 1):
                    if load(65, sum(sizes)) + comb(peaks, 2) <= 9 * comb(len(sizes), 2):
                        net = max(net, cost - (a - peaks))
    check(exceptional == {(7, 0, 1)} and gross < need + 20 and net < need)
    print("PASS boundary 65 27", gross, net, need, "gap", need - net, flush=True)


def verify(n, m):
    check(LIMITS[n] == m)
    x, e = local()
    need = n * (n - 1) - (2 + x + 4 * e) * base.audit.defect(n) + 12 * e
    if n == 65:
        verify27(need)
        return
    # Every subfamily has pair intersections at most nine.
    qmax = next(q for q in range(2, 22) if load(n, 25 * q) > 9 * comb(q, 2))
    check(load(n, 100) > 6 * comb(4, 2))
    check(CAPS == {24: (0, 0), 25: (8, 22), 26: (40, 54)})
    gross = net = 0
    for q in range(1, qmax):
        for a in range(q + 1 if m == 26 else 1):
            if load(n, 25 * q + a) > 9 * comb(q, 2):
                continue
            # a rows of size 26, q-a rows of size 25. Full adds 14
            # quarter units for either size. At most three after the cut.
            ordinary = 40 * a + 8 * (q - a)
            gross = max(gross, F(ordinary + 14 * q, 4))
            for full in range(min(q, 3) + 1):
                if load(n, 25 * q + a) + 3 * comb(full, 2) <= 9 * comb(q, 2):
                    net = max(net, F(ordinary + 14 * full, 4))
    check(gross < need + 20 and net < need, n, gross, net, need)
    print("PASS boundary", n, m, gross, net, need, "gap", need - net, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--propose", action="store_true")
    if parser.parse_args().propose:
        base.side.propose(rows, TABLE, COLUMNS)
    for n, m in LIMITS.items():
        verify(n, m)
