"""Price individual ear incidences and retained marks independently."""

import argparse
import csv
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, lcm
from pathlib import Path

import faces67
import polyfan_flex_boxes as boxes
import polyfan_side as side
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = tuple((p, 3) for p in (48, 49, 50, 51, 52, 53, 54, 56, 58)) + ((48, 5),)


def rows(*, high=False):
    for name, v, c, medium, slope in faces67.rows(high=high):
        if name.startswith("R "):
            _, w, f, flags, marks, *_ = name.split()
            # Transfer the negative entries to the independent ear price.
            if v["+flex"] < 0:
                v["+pay"] = v.pop("+flex")
            if (
                w == "GGGRXR"
                and f == "000000"
                and flags == "110000"
                and marks[1] == "1"
                and "4" in marks
            ):
                v["+double" if marks.count("4") == 2 else "+pay"] = 1
                v.pop("+flex", None)
            v["+restore"] -= medium
        if name.startswith("X ") and v["+flex"]:
            _, w, _, _, _, digits = name.split()
            # A possible mark needs two live flanks at the same R end.
            if not any(
                a == "R" and digits[2 * i - 1] in "15" and digits[2 * i] in "15"
                for i, a in enumerate(w)
            ):
                v.pop("+flex")
        yield name, v, c, slope
    # Ear payment <= p - 7.5 and <= p/2 - 4 + restoration, p = P/4.
    yield "run three", Counter({"+pay": -1}), -72, -4
    yield "run four", Counter({"+restore": 1, "+pay": -1}), -32, -2
    # Two incidences at one run five. Keep the two-triangle piece paid.
    yield "per ear", Counter({"+pay": 2, "+double": -1}), 0, 0
    yield "two ends", Counter({"+double": -1}), -48, 0
    yield "four ears", Counter({"+restore": 2, "+double": -1}), -16, 0
    yield "degree two", Counter({"+restore": 1}), 4, 0


def propose(source=rows, path=TABLE, columns_to_solve=COLUMNS, objective=None):
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix

    cases = list(dict.fromkeys(
        (tuple(sorted((k, n) for k, n in row.items() if n)), c, s)
        for _, row, c, s in source()
    ))
    keys = sorted({k for row, *_ in cases for k, n in row})
    idx = {k: i for i, k in enumerate(keys)}
    i, j, a = zip(*[(i, idx[k], n) for i, (row, *_) in enumerate(cases) for k, n in row])
    mat = csc_matrix((a, (i, j)), shape=(len(cases), len(keys)))
    bounds = [
        (0, None) if side.nonnegative(k) else (None, 0) if k == "xb" else (None, None)
        for k in keys
    ]
    bounds[idx["+support"]] = (0, 0)
    if objective is None:
        objective = {"X": 61, "E": 232}
    obj = [objective.get(k, 0) for k in keys]
    columns = []
    for p, r in columns_to_solve:
        bounds[idx["+flex"]] = (r / 2, r / 2)
        sol = linprog(
            obj,
            -mat,
            [-(c + s * (p - 48)) / 16 for _, c, s in cases],
            bounds=bounds,
            method="highs",
        )
        check(sol.success)
        tight = [
            (row, F(c + s * (p - 48), 16))
            for (row, c, s), gap in zip(cases, sol.slack)
            if gap < 1e-8
        ]
        tight.append(([("+flex", 1)], F(r, 2)))
        for k, v in zip(keys, sol.x):
            if abs(v) < 1e-8:
                tight.append(([(k, 1)], F(0)))
        values = faces67.recover(keys, sol.x, tight)
        den = lcm(16, *(q.denominator for q in values))
        amounts = {k: int(den * v) for k, v in zip(keys, values)}
        for row, c, s in cases:
            check(16 * sum(amounts[k] * a for k, a in row) >= den * (c + s * (p - 48)))
        columns.append([den, *amounts.values()])
        print("proposed", p, r, den, flush=True)
    with path.open("w", newline="", encoding="ascii") as dest:
        writer = csv.writer(dest, lineterminator="\n")
        writer.writerow(["key", *(f"{p}/{r}" for p, r in columns_to_solve)])
        writer.writerows(zip(["den", *keys], *columns, strict=True))


def shortfall():
    # Use no ear surplus in either small-deficit test. Even a missing
    # lattice edge can create at most two more degree-five vertices.
    for deficit, last in ((6, 18), (12, 17)):
        largest = 0
        for j in range(10, last + 1):
            v = 2 * j - 11 - deficit // 6
            if v < 8:
                continue
            for h in range(isqrt(12 * v - 4) + 1, j + 1):
                for x in range(2, h // 3 + 1):
                    for y in range(x, (h - x) // 2 + 1):
                        for t in range(h):
                            block = [
                                (a, b, t - a - b)
                                for a in range(x)
                                for b in range(y)
                                if 0 <= t - a - b < h - x - y
                            ]
                            for sites in combinations(block, v):
                                deg = boxes.degrees(set(sites))
                                extra = sum(k * w for k, w in deg.items()) - 6 * v + 2 * j
                                if extra >= 0 and deg[0] == deg[1] == 0:
                                    largest = max(largest, deg[5] + extra)
        check(largest == 3, deficit, largest)
    print("PASS small deficits without reusing the ear surplus")


def verify():
    shortfall()
    return verify_table(TABLE, COLUMNS)


def verify_table(path, columns):
    den, table = side.read(path, columns)
    check(not any(table["+support"]))
    tests = 0
    for name, row, base, slope in rows():
        terms = [(n, table[k]) for k, n in row.items() if n]
        for i, (p, r) in enumerate(columns):
            paid = sum(n * t[i] for n, t in terms)
            check(16 * paid >= den[i] * (base + slope * (p - 48)), name, p, r)
            tests += 1
    print("PASS independent ear prices", tests, "integer inequalities")
    return {
        col: (F(table["X"][i], den[i]), F(table["E"][i], den[i]))
        for i, col in enumerate(columns)
    }


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--propose", action="store_true")
    if cli.parse_args().propose:
        propose()
    for col, prices in verify().items():
        print(col, *prices)
