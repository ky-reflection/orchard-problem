"""No-high-line corner prices at 68. See corner68.md."""

import argparse
import csv
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb, isqrt, lcm
from pathlib import Path

import audit72 as audit
import exclusive68 as ex
import polyfan_flex_boxes as boxes
import polyfan_rim as rim
import polyfan_side as side
import tracks68
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = ((48, 4), (48, 5))
EXTRA = ("+strong", "+allg", "+bend")


def ordinary(name, row):
    _, w, f, _, out, _ = name.split()
    if f.count("1") >= 2:
        row["owe"] += sum(t == "X" and f[i - 1] == f[i] == "1" for i, t in enumerate(w))
    # An opposite ordinary corner pays the same offers as for xext.
    for key in EXTRA:
        row[key] += min(0, row["+xext"])
    if w == "RRRR" and f == "0001" and out[1] == "0":
        if out[0] + out[2] in ("00", "02", "20"):
            row["+strong"] += 1
        if out == "0000":
            row["+allg"] += 1
            row["+bend"] += 1


def regular(name, row, halves):
    _, w, f, flags, tag, *tail = name.split()
    bits = iter(tail[0] if tail else "")
    medium = sum(
        flags[i] == "1" and {tag[i], tag[(i + 1) % 6]} == {"4", "5"} for i in range(6)
    )
    for i, t in enumerate(w):
        if t != "X":
            continue
        far = {}
        for d in (-1, 1):
            j = (i + (d - 1) // 2) % 6
            if (
                f[j] == f[(j + d) % 6] == "0"
                and w[(i + d) % 6] == "R"
                and w[(i + 2 * d) % 6] == "G"
            ):
                far[d] = next(bits)
        if f[i - 1] != f[i]:
            # A boundary ray X,A,V1,U,...,F. Only a missing V1-U matters.
            d = 1 if f[i] == "0" else -1
            j = (i + (d - 1) // 2) % 6
            if (
                w[(i + d) % 6] == w[(i + 2 * d) % 6] == "R"
                and f[(j + d) % 6] == "0"
                and f[(j + 2 * d) % 6] == "1"
            ):
                row["+strong"] -= 1
        if f[i - 1] != "0" or f[i] != "0" or w[i - 1] + w[(i + 1) % 6] != "RR":
            continue
        for d, bit in far.items():
            # X,B,V2,T,V1,W. The far sector through B is triangular.
            j = (i + (d - 1) // 2) % 6
            if bit != "0" or far.get(-d, "1") != "1" or f[(j - 2 * d) % 6] == "1":
                continue
            if (
                w[(i - 2 * d) % 6] not in "GR"
                or f[(j - 3 * d) % 6] == "1"
                or not (
                    w[i - 3] == "G" or w[i - 3] == "R" and tag[(i + 2 * d) % 6] in "35"
                )
            ):
                row["+strong"] -= 1
                if len(far) == 2:
                    row["+allg"] -= 1
        if len(far) == 2 and far[1] != far[-1] and w[i - 3] == "R":
            # At an interior end put the middle apex first.
            d = 1 if far[1] == "0" else -1
            sig = "a" + tag[(i + 2 * d) % 6] + "0" + tag[(i - 2 * d) % 6] + "0"
            halves.add(sig)
            row["match" + sig] += 1
    check(next(bits, None) is None)
    for i, t in enumerate(w):
        if t != "R" or w[i - 1] + w[(i + 1) % 6] != "GG":
            continue
        if w[i - 3] == "X" and f[(i + 2) % 6] == f[i - 3] == "0":
            # The only X is opposite this R. Its two far bits are both present.
            check(len(tail) == 1 and len(tail[0]) == 2)
            if tail[0][0] != tail[0][1]:
                continue
        a = tag[i - 1].replace("-", "2") + f[i - 3]
        b = tag[(i + 1) % 6].replace("-", "2") + f[(i + 2) % 6]
        sig = "t" + min(a, b) + max(a, b)
        halves.add(sig)
        row["match" + sig] += 1
    return medium


def rows_with_slope(*, high=False):
    halves = set()
    for name, row, c, slope in rim.rows():
        medium = 0
        if name.startswith(("R ", "X ")):
            if not high and "H" in name.split()[1]:
                continue
            if name[0] == "X":
                ordinary(name, row)
            else:
                medium = regular(name, row, halves)
        yield name, row, c, medium, slope
    for a, b in combinations_with_replacement(sorted(halves), 2):
        for z in {b, b[0] + b[3:] + b[1:3]}:
            if all(a[i] + z[i] in rim.PAIRS for i in (1, 3)):
                row = Counter()
                row["match" + a] -= 1
                row["match" + b] -= 1
                if (a[0] == "a" and z[2] == "1") or (z[0] == "a" and a[2] == "1"):
                    row["+bend"] -= 1
                yield "link " + a + " " + z, row, 0, 0, 0
    yield "long", Counter({"E": 3, "+xext": -5, **dict.fromkeys(EXTRA, -5)}), 0, 0, 0


def rows():
    for name, row, c, medium, _ in rows_with_slope():
        yield name, row, c, medium


def propose():
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix

    cases = sorted(
        set(
            (tuple(sorted((k, n) for k, n in row.items() if n)), c, m)
            for _, row, c, m in rows()
        )
    )
    keys = sorted({k for row, _, _ in cases for k, n in row})
    idx = {k: i for i, k in enumerate(keys)}
    i, j, a = zip(
        *[(i, idx[k], n) for i, (row, _, _) in enumerate(cases) for k, n in row]
    )
    mat = csc_matrix((a, (i, j)), shape=(len(cases), len(keys)))
    bounds = [
        (0, None) if side.nonnegative(k) else (None, 0) if k == "xb" else (None, None)
        for k in keys
    ]
    obj = [{"X": 64, "E": 244}.get(k, 0) for k in keys]
    columns = []
    for _, r in COLUMNS:
        bounds[idx["+flex"]] = (r / 2, r / 2)
        bounds[idx["+support"]] = (0, 0)
        sol = linprog(
            obj,
            -mat,
            [-c / 16 - (r - 4) * m / 2 for _, c, m in cases],
            bounds=bounds,
            method="highs",
        )
        check(sol.success)
        values = [F(float(q)).limit_denominator(100000) for q in sol.x]
        den = lcm(16, *(q.denominator for q in values))
        columns.append([den, *(int(q * den) for q in values)])
    with TABLE.open("w", newline="", encoding="ascii") as dest:
        writer = csv.writer(dest, lineterminator="\n")
        writer.writerow(["key", *(f"{p}/{r}" for p, r in COLUMNS)])
        writer.writerows(zip(["den", *keys], *columns, strict=True))


def prices():
    den, table = side.read(TABLE, COLUMNS)
    check(not any(table["+support"]))
    count = 0
    for name, row, c, m in rows():
        for i, (_, r) in enumerate(COLUMNS):
            paid = sum(n * table[k][i] for k, n in row.items() if n)
            check(16 * paid >= den[i] * (c + 8 * (r - 4) * m), name, i)
            count += 1
    demand = [
        4428 - F(64 * table["X"][i] + 244 * table["E"][i], d) for i, d in enumerate(den)
    ]
    print("PASS no-high corner prices", count, demand)
    check(demand == [F(3484, 5), F(25236, 35)])
    return demand


def price23():
    # At most two positive pieces. The exceptional pair is 21 and 24.
    *_, options, sizes = boxes.interval_scan(23)
    check(max(sizes.values()) == 40 and 11 * (11 - 5) // 2 <= 40)
    check(max(2 * c + 5 * s for _, _, c, s in options) <= 32)
    for v in range(21, 41):
        j = isqrt(12 * v - 4) + 1
        if v + 21 <= 40 or boxes.expansion(v) + boxes.expansion(21) <= 23 * 22 // 6:
            if 6 * v - 12 * j + 66 > 0:
                check(v == 24 and boxes.expansion(22) + boxes.expansion(24) > 84)
                # At j=17 the grid has at most 24 sites. Full boxes
                # at equality have no degree-five vertex.
                check(all(s == 0 for w, _, c, s in options if w == 24 and c == 6))
                check(not any(w == 21 and c >= 0 for w, _, c, s in options))


def peak():
    check(ex.LIMITS[68, 48] == (582, 199))
    check(max(t[0] for t in ex.exceptions(68, 48)) == 624)
    check(ex.cap(48, audit.path.circle(68), 199, 618, audit.K(68, 48) // 6) == 618)
    models = list(ex.models(48, 618))
    check(
        {(M, t, g) for _, _, M, t, g in models}
        == {v for v in ex.exceptions(68, 48) if v[0] > 618}
    )
    for kind, label, M, t, g in models:
        if kind == "rank":
            check(69 <= label <= 72)
            for z in range(2, 46):
                for a in range(3, 45):
                    if abs(z - a) >= 3 and abs(3 * z - label) <= 3:
                        check(0 < abs(z + 2 * a - label) < 48)
        else:
            check(kind == "split" and label in ((27, 21), (28, 20)))
            N, x = label
            if 3 * (x - 3) >= 2 * N:
                check(3 * (x - 3) == 2 * N)
                from itertools import combinations

                residues = Counter(sum(row) % N for row in combinations(range(x), 3))
                check(6 * (t + min(residues[j] for j in range(N))) > audit.K(68, 48))
    # At 29 the nine shared points exhaust the union.
    check(ex.bound(68, 48, 29) == 696)
    nominal = audit.K(68, 48) + 3 * 9 * 20 + 9 * 8
    cross = 39 * 47 + 20 * 28 + 64 - 39 * 20
    for u, d, p in ex.offers(68, 48):
        for w, e, q in ex.offers(68, 29):
            if 6 * (u + w) <= nominal and 2 * (d + e) <= cross:
                check(min(p, 618) + q <= 690)


def packing(m, charges, lower, higher):
    k = 68 - m
    primary = tracks68.BOUNDS[m][3]
    if m == 47:
        # At price two, supports through 21 have zero allowance.
        check(primary + 15 + 123 < higher)
        bottom, top = 22, 29
        cost = {22: 12}
        for a in range(23, 30):
            cost[a] = charges(68, a, audit.path.pure(a))[1] // 8 + 6
        check(charges(68, 30, audit.path.pure(30))[1] == 117 * 16)
        limit = lower
        marked = primary + 12
    else:
        bottom, top = 21, min(28, k + 9)
        cost = {21: 3, 22: 15, 23: 32}
        for a in range(24, top + 1):
            cost[a] = charges(68, a, audit.path.pure(a))[1] // 8 + 12
        limit = higher
        marked = 634 if m == 48 else primary + 15
        if m == 48:
            check(max(696 + 25, 690 + 30) < higher)
    for a in range(23, k + 10):
        check(charges(68, a, audit.path.pure(a))[1] % 8 == 0)
    check(9 * k <= 12 * m)

    def visit(q, H, last, b):
        best = 0
        for a in range(bottom, last + 1):
            r = q + 1
            z = H + a
            small = b + int(a == 21)
            pairs = sum(i // m for i in range(9 * r)) + sum(
                i // k for i in range(z - 9 * r)
            )
            if pairs + comb(small, 2) > 9 * comb(r, 2):
                continue
            check(r < 60)
            best = max(best, cost[a] + visit(r, z, a, small))
        return best

    secondary = F(visit(0, 0, top, 0), 2)
    check(secondary == F((192, 171, 162, 138, 102, 78, 57)[m - 47], 2))
    check(marked + secondary < limit)
    print(
        "PASS corner",
        68,
        m,
        "top through",
        top,
        "bill",
        marked + secondary,
        "gap",
        limit - marked - secondary,
    )


def verify(charges):
    lower, higher = prices()
    price23()
    peak()
    check(set(tracks68.BOUNDS) == set(range(47, 54)))
    for m in tracks68.BOUNDS:
        packing(m, charges, lower, higher)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--propose", action="store_true")
    if cli.parse_args().propose:
        propose()
    import frontier60

    tracks68.verify(frontier60.demand, frontier60.charges)
    verify(frontier60.charges)
