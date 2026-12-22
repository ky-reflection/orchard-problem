"""Full boundary matching after removing high lines. See faces67.md."""

import argparse
import csv
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import lcm
from pathlib import Path

import corner68
import polyfan_rim as rim
import polyfan_side as side
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = ((50, 3), (48, 5))


def pair(prefix, a, b):
    return prefix + "_" + min(a, b) + "_" + max(a, b)


def vertex(name, row):
    """Return the two directed side descriptions at each failed corner."""
    t, w, f, _, code, *more = name.split()
    n = len(w)
    check(n == (4 if t == "X" else 6))
    bits = iter(more[0] if more else "") if t == "R" else iter(())
    marks = code.replace("-", "2") if t == "R" else more[0]
    signed = 1 if t == "R" else -1
    links = {}
    for i, a in enumerate(w):
        if (t, a) not in (("R", "X"), ("X", "R")):
            continue
        # In either orientation read the apex on the other side of RR.
        for d in (-1, 1):
            j = (i + (d - 1) // 2) % n
            b = (i + d) % n
            c = (i + 2 * d) % n
            if f[j] == "1":
                label = "Q"
            elif w[b] in "XH":
                label = w[b]
            elif t == "R":
                if f[(j + d) % n] == "1":
                    label = "1"
                elif w[c] == "G":
                    label = "g" + marks[c] + next(bits)
                else:
                    label = "2" if w[c] in "RH" else "J"
            elif code[j] != "0":
                label = code[j]
            else:
                label = "g" + marks[2 * j + (d < 0)] + f[(j + d) % n]
            links[i, d] = label
        row[pair("r", links[i, -1], links[i, 1])] += signed
        if t == "R":
            # No interior offer with an ordinary flank for either claim.
            for d in (-1, 1):
                middle = links[i, d]
                if middle.startswith("g") and middle[-1] == "0" and links[i, -d] == "J":
                    row["+strong"] += 1
                    row["+xext"] += 1
    check(next(bits, None) is None)

    for j, failed in enumerate(f):
        if failed == "0" and (t != "R" or w[j] + w[(j + 1) % n] != "RR"):
            continue
        labels = []
        for d in (-1, 1):
            i = (j + (d > 0)) % n
            b = (i + d) % n
            if f[(j + d) % n] == "1":
                out = "Q"
            elif w[b] == "G":
                out = "G" + marks[b]
                if failed == "1" and marks[b] == "5":
                    out += f[(j - 2 * d) % n]
            elif failed == "1" and {t, w[i]} == {"R", "X"} and w[b] == "R":
                other = links[i, d]
                out = "R" + ("0" + other[1] if other.startswith("g") else other)
            elif failed == "1" and t == w[i] == "R" and w[b] == "X":
                far = links[b, d]
                out = "X!" if far.startswith("g") and far[-1] == "0" else "X"
            else:
                out = w[b]
            labels.append(w[i] + out if failed == "1" else out)
        if failed == "0":
            row[pair("t", *labels)] += 1
        elif all(s[0] != "H" for s in labels):
            # No price at corners adjacent to H. At most one priced
            # corner remains on a quadrilateral containing H.
            special = t == "X" and w == "RRRR" and f.count("1") == 1 and code[j - 2] != "1"
            yield ("Xo" if special else t, *sorted(labels))


def triangles(*, high=False):
    types = [(t, t) for t in ("QRXH" if high else "QRX")]
    types.extend(("G" + a, "G" + b) for a, b in rim.PAIRS)
    for edges in product(types, repeat=3):
        row = Counter()
        for i in range(3):
            row[pair("t", edges[i][0], edges[i - 1][1])] -= 1
        yield "triangle " + str(edges), row


def key(shape):
    return "s_" + "_".join(shape)


@cache
def compatible(x, y):
    if x[0] == y[0] == "X":
        return x != "X!" or y != "X!"
    if x[0] == y[0] == "G":
        return x[1] + y[1] in rim.PAIRS and not x == y == "G50"
    return x == y


def faces(shapes):
    # The first vertex can be chosen least, and its outgoing side greatest.
    starts = defaultdict(list)
    for shape in sorted(shapes):
        t, x, y = shape
        row = Counter({"E": 3, key(shape): -5})
        if t == "R":
            if x[0] == y[0] == "X":
                row["+opp"] -= 5
            if x[0] != y[0]:
                row["+arctic"] -= 5
        if t == "Xo":
            for k in (*corner68.EXTRA, "+xext"):
                row[k] -= 5
        yield "long " + str(shape), row
        for u, v in sorted({(x, y), (y, x)}):
            starts[u[0], t[0]].append((shape, u[1:], v))

    @cache
    def following(t, y):
        return [
            (shape, v)
            for shape, u, v in starts[t, y[0]]
            if compatible(y[1:], u)
        ]

    seen = set()
    for a in sorted(shapes):
        t, x, y = a
        for b, z in following(t[0], y):
            if b < a:
                continue
            for c, v in following(b[0][0], z):
                if c < a or v[0] != x[0] or t == c[0] == "Xo":
                    continue
                for d, p in following(c[0][0], v):
                    if d < a or p[0] != t[0] or b[0] == d[0] == "Xo":
                        continue
                    if not compatible(p[1:], x[1:]):
                        continue
                    ids = tuple(sorted((a, b, c, d)))
                    if ids not in seen:
                        seen.add(ids)
                        yield "quad " + str(ids), Counter({key(s): -ids.count(s) for s in ids})


def rows(*, high=False):
    shapes = set()
    for name, row, base, medium, slope in corner68.rows_with_slope(high=high):
        if name.startswith(("X ", "R ")):
            for shape in vertex(name, row):
                shapes.add(shape)
                row[key(shape)] += 1
        yield name, row, base, medium, slope
    for source in (triangles(high=high), faces(shapes)):
        for name, row in source:
            yield name, row, 0, 0, 0


def bill(p, r, base, medium, slope):
    return base + slope * (p - 48) + medium * max(0, 8 * r - 2 * (p - 32))


def recover(keys, amounts, tight):
    """Reconstruct the active equalities over Q. All rows are rechecked later."""
    pivots = {}
    for row, rhs in sorted(tight, key=lambda item: len(item[0])):
        coeff = {k: F(v) for k, v in row}
        while coeff:
            k = min(coeff)
            scale = coeff.pop(k)
            if k not in pivots:
                pivots[k] = {a: v / scale for a, v in coeff.items()}, rhs / scale
                break
            rest, value = pivots[k]
            rhs -= scale * value
            for a, v in rest.items():
                coeff[a] = coeff.get(a, 0) - scale * v
                if coeff[a] == 0:
                    del coeff[a]
        else:
            check(rhs == 0)
    result = {}
    for k, v in reversed(list(zip(keys, amounts))):
        if k in pivots:
            rest, value = pivots[k]
            result[k] = value - sum(b * result[a] for a, b in rest.items())
        else:
            result[k] = F(float(v)).limit_denominator(10000)
    return [result[k] for k in keys]


def propose():
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix

    cases = sorted({
        (tuple(sorted((k, n) for k, n in row.items() if n)), c, m, s)
        for _, row, c, m, s in rows()
    })
    keys = sorted({k for row, *_ in cases for k, n in row})
    idx = {k: i for i, k in enumerate(keys)}
    i, j, a = zip(*[(i, idx[k], n) for i, (row, *_) in enumerate(cases) for k, n in row])
    mat = csc_matrix((a, (i, j)), shape=(len(cases), len(keys)))
    bounds = [
        (0, None) if side.nonnegative(k) else (None, 0) if k == "xb" else (None, None)
        for k in keys
    ]
    columns = []
    for (p, r), x in zip(COLUMNS, (-2.75, -4.3), strict=True):
        bounds[idx["+flex"]] = (r / 2, r / 2)
        bounds[idx["+support"]] = (0, 0)
        bounds[idx["X"]] = (x, x)
        bounds[idx["E"]] = (16, 16)
        sol = linprog(
            [0] * len(keys),
            -mat,
            [-bill(p, r, c, m, s) / 16 for _, c, m, s in cases],
            bounds=bounds,
            method="highs",
        )
        check(sol.success)
        tight = [
            (row, F(bill(p, r, c, m, s), 16))
            for (row, c, m, s), gap in zip(cases, sol.slack)
            if gap < 1e-8
        ]
        for k, v in zip(keys, sol.x):
            if abs(v) < 1e-8 or k in ("E", "X", "+flex"):
                tight.append(([(k, 1)], F(float(v)).limit_denominator(100)))
        values = recover(keys, sol.x, tight)
        den = lcm(16, *(q.denominator for q in values))
        columns.append([den, *(int(q * den) for q in values)])
    with TABLE.open("w", newline="", encoding="ascii") as dest:
        writer = csv.writer(dest, lineterminator="\n")
        writer.writerow(["key", *(f"{p}/{r}" for p, r in COLUMNS)])
        writer.writerows(zip(["den", *keys], *columns, strict=True))


def verify():
    den, table = side.read(TABLE, COLUMNS)
    check(not any(table["+support"]))
    counts = Counter()
    for name, row, c, medium, slope in rows():
        counts[name.partition(" ")[0]] += 1
        for i, (p, r) in enumerate(COLUMNS):
            paid = sum(n * table[k][i] for k, n in row.items() if n)
            check(16 * paid >= den[i] * bill(p, r, c, medium, slope), name, i)
    print("PASS face prices", sum(counts.values()) * len(COLUMNS), "checks", den)
    print("  shapes", counts["long"] - 1, "quadrilaterals", counts["quad"])
    return [(F(table["X"][i], d), F(table["E"][i], d)) for i, d in enumerate(den)]


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--propose", action="store_true")
    if cli.parse_args().propose:
        propose()
    print(verify())
