"""Fixed-p prices for the flex count of polyfan_flex.md.

The certificate uses integers. Only the optional proposal needs SciPy.
"""
import argparse
import csv
from collections import Counter
from fractions import Fraction
from math import comb, lcm
from pathlib import Path

import polyfan_peak as base
from fan_local import require
from polyfan_close import nonnegative

TABLE = Path(__file__).with_suffix(".csv")
RATES = (
    ("1", "-11/3", "50/3"),
    ("6/5", "-196/55", "365/22"),
    ("5/4", "-651/188", "778/47"),
    ("3/2", "-113/32", "265/16"),
)
HEADER = ["lambda", *(a for a, _, _ in RATES)]


def rows():
    for name, row, cost in base.rows():
        if name.startswith("R "):
            _, w, f, flags, mark, *tail = name.split()
            if w == "GGGRXR" and "1" not in f and flags == "110000" and mark[1] == "1":
                require(len(tail) == 1 and len(tail[0]) == 2, name)
                if "0" in tail[0]:
                    row["+flex"] += 1
            for i in range(6):
                if (mark[i] == "1" and flags[i - 1] == flags[i] == "1"
                        and (w[i - 3] != "X" or f[i - 3] == "1")):
                    row["+flex"] -= (mark[i - 1] + mark[(i + 1) % 6]).count("4")
        elif name.startswith("X "):
            _, w, f, *_ = name.split()
            if w.count("R") == 3 and f.count("1") <= 1:
                row["+flex"] -= 1
        yield name, row, cost


def propose():
    import os

    for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
        os.environ[key] = "1"
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix

    cases = dict.fromkeys((tuple(sorted((k, n) for k, n in row.items() if n)), cost)
                          for _, row, cost in rows())
    keys = sorted({k for row, _ in cases for k, n in row})
    index = {k: i for i, k in enumerate(keys)}
    i, j, a = zip(*[(i, index[k], n) for i, (row, _) in enumerate(cases) for k, n in row])
    matrix = csc_matrix((a, (i, j)), shape=(len(cases), len(keys)))
    bounds = [(0, None) if nonnegative(k) else (None, 0) if k == "xb" else (None, None) for k in keys]
    objective = [{"X": 69, "E": 264, "A": 0.0001}.get(k, 0) for k in keys]
    columns = []
    for price, _, _ in RATES:
        target = float(Fraction(price))
        bounds[index["+flex"]] = (target, target)
        sol = linprog(objective, -matrix, [-c / 16 for _, c in cases], bounds=bounds, method="highs")
        require(sol.success)
        numbers = [Fraction(float(v)).limit_denominator(100000) for v in sol.x]
        den = lcm(16, *(x.denominator for x in numbers))
        columns.append([den, *(int(den * x) for x in numbers)])
    with TABLE.open("w", encoding="ascii", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(HEADER)
        writer.writerows(zip(["den", *keys], *columns))


def read():
    table = {}
    with TABLE.open(encoding="ascii") as source:
        reader = csv.reader(source)
        require(next(reader) == HEADER)
        for k, *values in reader:
            require(k not in table and len(values) == len(RATES), k)
            table[k] = tuple(map(int, values))
    den = table.pop("den")
    for j, (amount, x, e) in enumerate(RATES):
        d = den[j]
        require(d > 0 and d % 16 == 0)
        for key, val in (("X", x), ("E", e), ("A", "35"), ("+flex", amount)):
            require(table[key][j] == d * Fraction(val), j, key)
        require(table["xb"][j] <= 0 and 2 * d + table["X"][j] + 4 * table["E"][j] > 0)
    for k, values in table.items():
        require(not nonnegative(k) or min(values) >= 0, k)
    return den, table


def audit():
    den, table = read()
    counts = Counter()
    for name, row, need in rows():
        counts[name[0]] += 1
        terms = [(n, table[k]) for k, n in row.items() if n]
        for j, d in enumerate(den):
            got = sum(a * prices[j] for a, prices in terms)
            require(16 * got >= d * need, j, name, got, need)
    print("PASS local", dict(counts), len(den) * sum(counts.values()), "comparisons")

    total, least = 0, None
    for r in range(4, 14):
        cap = r * (89 - r) // 2
        for v in range(8, cap + 1):
            j = min(h + (2 * v + h - 1) // h for h in range(2, r - 1))
            for k, d in enumerate(den):
                x, e, a = (table[key][k] for key in ("X", "E", "A"))
                pay = (x + 4 * e) * comb(r, 2) + 4 * e * (r - 3) - 2 * r * a
                slack = v * pay - cap * d * max(0, 6 * v - 12 * j + 66)
                require(slack > 0, k, r, v)
                test = (Fraction(slack, v * d), k, r, v)
                least = min(least, test) if least is not None else test
                total += 1
    print("PASS reducible", total, "comparisons, minimum margin and (column,r,v)", *least)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--propose", action="store_true")
    if parser.parse_args().propose:
        propose()
    audit()
