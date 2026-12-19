"""Allow high corners in the complete face calculation. See euler65.md."""

import argparse
from fractions import Fraction as F
from functools import cache, partial
from pathlib import Path

import polyfan_side as side
import population67
import rays65
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = ((48, 3), (48, 5), (54, 3), (54, 5))
rows = partial(rays65.rows, high=True)


@cache
def verify():
    rays65.shortfall()
    side.audit(rows, TABLE, COLUMNS)
    den, table = side.read(TABLE, COLUMNS)
    check(not any(table["+support"]))
    return {
        col: tuple(F(table[k][i], den[i]) for k in ("X", "E", "A"))
        for i, col in enumerate(COLUMNS)
    }


@cache
def demand(n, p, r2=3):
    x, e, a = verify()[p, r2]
    return population67.demand(n, x, e) + population67.reserve(n, p, x, e, a)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--propose", action="store_true")
    if cli.parse_args().propose:
        rays65.propose(rows, TABLE, COLUMNS, {"X": 55, "E": 204, "A": 8})
    for col, data in verify().items():
        print(col, data)
        for n in range(60, 66):
            print("with a high line", n, demand(n, *col))
