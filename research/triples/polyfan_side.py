"""Refined quadrilateral certificates. Only --propose uses SciPy."""

import argparse
import csv
from fractions import Fraction as F
from collections import Counter
from itertools import combinations_with_replacement
from math import comb, lcm
from pathlib import Path

import polyfan_flex as base
from fan_local import require
from polyfan_close import nonnegative

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = tuple(
    (p, r) for p in (48, 49, 50, 51, 52, 53, 54, 56, 58, 59, 60, 64) for r in (0, 3)
)


def rows():
    for name, v, c in base.rows():
        slope = 0
        if name.startswith("R "):
            _, w, f, flags, marks, *_ = name.split()
            for i in range(6):
                j = (i + 1) % 6
                if (
                    f[i] == "1"
                    and w[i] == w[j] == "R"
                    and not (
                        w[i - 1] in "GR"
                        and w[(j + 1) % 6] in "GR"
                        and f[i - 1] == f[j] == f[i - 2] == f[(j + 1) % 6] == "0"
                    )
                ):
                    left = "Q" if f[i - 1] == "1" else w[i - 1]
                    right = "Q" if f[j] == "1" else w[(j + 1) % 6]
                    v["+xext"] += 1
                    v["+at" + "".join(sorted((left, right)))] -= 1
                if w[i] == "X" and f[i - 1] != f[i]:
                    d = 1 if f[i] == "0" else -1
                    if w[(i - d) % 6] == "R":
                        p = (
                            w[(i - 2 * d) % 6]
                            if f[(i - (3 * d + 1) // 2) % 6] == "0"
                            else "Q"
                        )
                        v["+side" + p] -= 1
                if flags[i] == "1" and (marks[i] == "4") != (marks[j] == "4"):
                    h = i if marks[i] != "4" else j
                    if marks[h] == "5":
                        slope -= 2
                        v["+support"] -= 1
                    elif flags[h - 1] == flags[h] == "1":
                        slope -= 4
                        ordinary = w[h - 3] == "X" and f[h - 4] == f[h - 3] == "0"
                        v["+support"] += 1 if ordinary else -1
                    else:
                        v["+support"] += 1
        elif name.startswith("G "):
            r = max(map(len, (name[2:] * 2).split("R")))
            slope = max(0, r - 3) * 4
            if r == 3:
                v["+support"] -= 2
        yield name, v, c, slope
    for p, q in combinations_with_replacement(sorted("GRXHQ"), 2):
        if p == q == "G":
            continue
        v = Counter(["+at" + p + q, "+side" + p, "+side" + q])
        v["+xext"] = -1
        yield "split " + p + q, v, 0, 0


def propose(source=rows, path=TABLE, columns_to_solve=COLUMNS):
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix

    cases = list(
        dict.fromkeys(
            (tuple(sorted((k, n) for k, n in v.items() if n)), c, s)
            for _, v, c, s in source()
        )
    )
    keys = sorted({k for v, _, _ in cases for k, n in v})
    idx = {k: i for i, k in enumerate(keys)}
    i, j, a = zip(*[(i, idx[k], n) for i, (v, _, _) in enumerate(cases) for k, n in v])
    mat = csc_matrix((a, (i, j)), shape=(len(cases), len(keys)))
    bounds = [
        (0, None) if nonnegative(k) else (None, 0) if k == "xb" else (None, None)
        for k in keys
    ]
    objective = [{"X": 69, "E": 264, "A": 0.0001}.get(k, 0) for k in keys]
    columns = []
    for p, r in columns_to_solve:
        bounds[idx["+flex"]] = (r / 2, r / 2)
        sol = linprog(
            objective,
            -mat,
            [-(c + s * (p - 48)) / 16 for _, c, s in cases],
            bounds=bounds,
            method="highs",
        )
        require(sol.success)
        amounts = [F(float(v)).limit_denominator(100000) for v in sol.x]
        den = lcm(16, *(v.denominator for v in amounts))
        columns.append([den, *(int(den * v) for v in amounts)])
    with path.open("w", encoding="ascii", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(["key", *(f"{p}/{r}" for p, r in columns_to_solve)])
        writer.writerows(zip(["den", *keys], *columns, strict=True))


def read(path=TABLE, columns=COLUMNS):
    table = {}
    with path.open(encoding="ascii") as f:
        reader = csv.reader(f)
        require(next(reader) == ["key", *(f"{p}/{r}" for p, r in columns)])
        for k, *values in reader:
            require(k not in table and len(values) == len(columns))
            table[k] = tuple(map(int, values))
    den = table.pop("den")
    for k, amounts in table.items():
        require(not nonnegative(k) or min(amounts) >= 0, k)
    for j, (p, r) in enumerate(columns):
        d = den[j]
        require(d > 0 and d % 16 == 0 and 2 * table["+flex"][j] == r * d)
        require(table["xb"][j] <= 0 and 2 * d + table["X"][j] + 4 * table["E"][j] > 0)
    return den, table


def audit(source=rows, path=TABLE, columns=COLUMNS):
    den, table = read(path, columns)
    total = 0
    for name, v, c, s in source():
        terms = [(a, table[k]) for k, a in v.items() if a]
        for j, (p, _) in enumerate(columns):
            got = sum(a * t[j] for a, t in terms)
            require(16 * got >= den[j] * (c + s * (p - 48)), name, p, j, got)
            total += 1
    print("PASS local", total)
    count = 0
    for r in range(4, 14):
        cap = r * (89 - r) // 2
        for v in range(8, cap + 1):
            j = min(h + (2 * v + h - 1) // h for h in range(2, r - 1))
            for i, (p, _) in enumerate(columns):
                x, e, a = (table[k][i] for k in ("X", "E", "A"))
                pay = (x + 4 * e) * comb(r, 2) + 4 * e * (r - 3) - 2 * r * a
                require(
                    4 * v * pay > cap * den[i] * max(0, 24 * v - p * (j - 9) - 168),
                    p,
                    r,
                    v,
                )
                count += 1
    print("PASS reducible", count)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--propose", action="store_true")
    if cli.parse_args().propose:
        propose()
    audit()
