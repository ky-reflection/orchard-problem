"""Separate nonadjacent run-five rays around a high vertex. See crown61.md."""

import argparse
from fractions import Fraction as F
from pathlib import Path

import euler65
import population67
import rays65
from audit_120 import check

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = ((48, 5),)
REMAINING = {61: range(43, 50), 62: (45, 46)}


def rows():
    for name, row, base, slope in euler65.rows():
        if name.startswith("R GGGRHR 000000 110000 ") and name.split()[4][1] == "1":
            row["+crown"] += 1
        yield name, row, base, slope


def verify():
    euler65.side.audit(rows, TABLE, COLUMNS)
    den, amounts = euler65.side.read(TABLE, COLUMNS)
    x, e, a, price = (F(amounts[k][0], den[0]) for k in ("X", "E", "A", "+crown"))
    check(not any(amounts["+support"]))
    check(price >= 0 and a >= 0 and a + price / 2 <= 28)
    check(amounts["+flex"][0] * 2 == 5 * den[0])
    floor = {}
    for n in REMAINING:
        floor[n] = (population67.demand(n, x, e)
                    + population67.reserve(n, 48, x, e, a + price / 2))
        check(floor[n] > {61: 539, 62: 570}[n])
        print("PASS separated high rays", n, "demand", floor[n])
    return floor


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--propose", action="store_true")
    if cli.parse_args().propose:
        rays65.propose(rows, TABLE, COLUMNS, {"X": 51, "E": 188, "A": 8, "+crown": 4})
    verify()
