"""Joint marks at an ordinary vertex and across regular triangles. See polyfan_rim.md."""

import argparse
from collections import Counter
from itertools import product
from pathlib import Path

import polyfan_side as side
from fan_local import require

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = tuple((p, 3) for p in (48, 49, 50, 51, 52, 53, 54, 56, 58, 59, 60, 64))
PAIRS = "00 02 20 04 40 13 31 22 24 42 55".split()


def rim(a, b):
    return "rim" + "".join(sorted((a, b)))


def regular(name, row):
    _, w, f, _, marks, *more = name.split()
    bits = iter(more[0] if more else "")
    for i, t in enumerate(w):
        j = (i + 1) % 6
        if t == w[j] == "R" and f[i] == "0":
            a = w[i - 1] if f[i - 1] == "0" else "Q"
            b = w[(j + 1) % 6] if f[j] == "0" else "Q"
            row["tri" + "".join(sorted(a + b))] += 1
        if t != "X":
            continue
        # Same order of far bits as in polyfan_close.regular.
        sides = []
        for d in (-1, 1):
            k = (i + (d - 1) // 2) % 6
            if f[k] == "1":
                sides.append("Q")
            elif (
                w[(i + d) % 6] != "R"
                or f[(k + d) % 6] == "1"
                or w[(i + 2 * d) % 6] != "G"
            ):
                sides.append("D")
            else:
                mark = marks[(i + 2 * d) % 6].replace("-", "2")
                sides.append(mark + next(bits))
        row[rim(*sides)] += 1
    require(next(bits, None) is None)


def ordinary(name, row):
    _, w, f, _, out = name.split()
    choices = []
    for i, j in enumerate((1, 2, 3, 0)):
        if f[i] == "1":
            choices.append(("QQ",))
        elif w[i] == w[j] == "R" and out[i] == "0":
            choices.append(PAIRS)
        else:
            choices.append(("DD",))
    for edges in product(*choices):
        item = row.copy()
        for i, t in enumerate(w):
            if t != "R":
                continue
            a, b = edges[i - 1][1], edges[i][0]
            if a.isdigit():
                a += f[i - 2]
            if b.isdigit():
                b += f[(i + 1) % 4]
            item[rim(a, b)] -= 1
        yield name + " " + "".join(edges), item


def rows():
    for name, row, c, s in side.rows():
        if name.startswith("X "):
            for label, item in ordinary(name, row):
                yield label, item, c, s
        else:
            if name.startswith("R "):
                regular(name, row)
            yield name, row, c, s
    for outer in product("QRXHG", repeat=3):
        row = Counter()
        for i in range(3):
            row["tri" + "".join(sorted(outer[i] + outer[i - 1]))] -= 1
        yield "triangle " + "".join(outer), row, 0, 0


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--propose", action="store_true")
    if cli.parse_args().propose:
        side.propose(rows, TABLE, COLUMNS)
    side.audit(rows, TABLE, COLUMNS)
