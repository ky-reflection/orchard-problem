"""Transfer a hot offer to a second ordinary corner. See turn61.md."""

import argparse
from fractions import Fraction as F
from pathlib import Path

import hinge61
import population67
import rays65
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = ((50, 7), (54, 6), (48, 3))


def rows():
    for name, v, c, s in hinge61.rows():
        if name.startswith("R "):
            _, w, f, _, marks, *_ = name.split()
            v["+turn"] = v["heat"]
            for i, a in enumerate(w):
                if a != "R":
                    continue
                for d in (-1, 1):
                    # Read w,V,R,T,U,d at the potential payer.
                    seq = "".join(w[(i + j*d) % 6] for j in range(6))
                    fail = "".join(f[(i + j*d - (d < 0)) % 6] for j in range(6))
                    if marks[(i+d) % 6] != "1" or fail[5] == "1":
                        continue
                    if fail[3:5] != "10":
                        continue
                    if seq[5] == "X":
                        v["+turn"] -= 1
                    elif seq[5] == "R" and seq[4] == "X":
                        v["+turn"] += 1
        if name.startswith("X "):
            _, w, f, _, codes, _ = name.split()
            if w != "RRRR" or f.count("1") != 1:
                for i, a in enumerate(w):
                    j = i if f[i] == "0" else i - 1
                    if a == "R" and f[i] != f[i-1] and codes[j] == "2":
                        v["+turn"] -= 1
        if name.startswith("long ('X"):
            v["+turn"] -= 5 * name.count("'RR2'")
        yield name, v, c, s


def prices():
    den, table = rays65.side.read(TABLE, COLUMNS)
    check(not any(table["+support"]))
    for name, row, c, s in rows():
        terms = [(v, table[k]) for k, v in row.items() if v]
        for i, (p, r) in enumerate(COLUMNS):
            check(16 * sum(v * t[i] for v, t in terms) >= den[i] * (c + (p - 48) * s), name)
    return {(n, p): population67.demand(n, *(F(table[k][i], den[i]) for k in ("X", "E")))
            for i, (p, r) in enumerate(COLUMNS) for n in (61, 62)}


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--propose", action="store_true")
    if cli.parse_args().propose:
        rays65.propose(rows, TABLE, COLUMNS, {"X": 57, "E": 216})
    print(prices())
