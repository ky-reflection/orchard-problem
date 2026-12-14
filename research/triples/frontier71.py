"""Original partial 71-point replay. For the extension see frontier60.py."""

import argparse
import csv
from functools import cache
from io import StringIO
from itertools import combinations_with_replacement
from math import isqrt
from pathlib import Path

import audit72 as audit
import deep_cut_64
import descent72 as calc
import fan_labels_boxes as boxes
from audit_120 import check

TARGET = Path(__file__).with_name("frontier71.csv")
CELLS = (40, 46, 51, 57)
PIECE = (6, 18, 24, 36)


@cache
def generation_cap(m, p):
    # Enumerate by number of sites. The expansion uses the class label bound.
    cells = CELLS[m - 23]
    choices = []
    for v in range(24, cells + 1):
        labels = isqrt(12 * v - 4) + 1
        j = max(labels, (6 * v + 66 - PIECE[m - 23] + 11) // 12)
        y = 96 * v - 4 * p * (j - 9) - 672
        if y > 0:
            choices.append((y, v, v + labels + 3))
    best = max([0] + [a for a, _, _ in choices])
    for (a, v, x), (b, w, y) in combinations_with_replacement(choices, 2):
        if v + w <= cells or x + y <= m * (m - 3) // 6 + 1:
            best = max(best, a + b)
    return best


@cache
def by_sites(n, m, H):
    val = calc.cost(n, m, H)
    if not 23 <= m <= 26:
        return val
    rates = tuple(min(x, generation_cap(m, p)) for x, p in zip(val, calc.P))
    return rates + (val[-1] if m < 26 else rates[0] + 96,)


@cache
def check_cap(m, p):
    # Independently optimize the signed price by chain count first.
    # For one chain count keep all affordable expansion weights.
    cells = CELLS[m - 23]
    best = 0
    by_weight = {}
    by_size = {}
    for j in range(10, 4 * cells + 1):
        v = min(cells, (j * j + 3) // 12, 2 * j - 11 + PIECE[m - 23] // 6)
        for x in range(8, v + 1):
            pay = 96 * x - 4 * p * (j - 9) - 672
            if pay <= 0:
                continue
            check(x >= 24 and j >= 17)
            lab = next(r for r in range(1, j + 1) if r * r + 3 >= 12 * x)
            weight = x + lab + 3
            best = max(best, pay)
            by_weight[weight] = max(by_weight.get(weight, 0), pay)
            by_size[x] = max(by_size.get(x, 0), pay)
    for data, cap in [(by_weight, m * (m - 3) // 6 + 1), (by_size, cells)]:
        for x in data:
            for y in data:
                if x + y <= cap:
                    best = max(best, data[x] + data[y])
    check(best == generation_cap(m, p), m, p, best)
    return best


@cache
def by_chains(n, m, H, p):
    v = audit.price(n, m, H, p)
    if not 23 <= m <= 26:
        return v
    if p == "flex":
        return v if m < 26 else by_chains(n, m, H, "48") + 96
    return min(v, check_cap(m, int(p)))


def certify():
    yield ("n", "first", "last", "nominal_min", "nominal_max", "left", "right", "price")
    for row in calc.test(71, 0, 0, 32, by_sites):
        yield (71, 0, 32, 0, 0, *row)
    for m in range(33, 46):
        parts = calc.rec(71, m, 0, calc.pb.allowance(71, m) // 6, by_sites)
        check(parts, m)
        for lo, hi, blocks in parts:
            for row in blocks:
                yield (71, m, m, lo, hi, *row)


def main(write):
    for m in range(23, 27):
        check(
            max(len(r) for a in range(12, m + 1) for _, r in boxes.models(a))
            == CELLS[m - 23]
        )
        check(max(boxes._exact(a)[0] for a in range(12, m + 1)) == PIECE[m - 23])
        check(3 * 24 > CELLS[m - 23] and min(3 * 44, 75 + 44) > m * (m - 3) // 6 + 1)
        for p in calc.P:
            check_cap(m, p)
    # Mixed pieces on complete pairs have no positive charge here.
    for N in range(8, 14):
        check(not any(calc.B.pair(N)) and not any(calc.B.circle(N)))
    buf = StringIO()
    csv.writer(buf, lineterminator="\n").writerows(certify())
    if write:
        TARGET.write_text(buf.getvalue(), encoding="ascii", newline="\n")
    check(TARGET.read_text(encoding="ascii") == buf.getvalue())
    audit.weights()
    audit.scalar(TARGET.name, {71: (33, 46, 58)}, by_chains)
    check(deep_cut_64.first(71) == 58)
    print("PASS large-cubic arithmetic", dict(deep_cut_64.verify()))
    print("71 conditional regions: 0..45 and 58..71. See frontier60.py for the later extension.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true")
    main(cli.parse_args().write)
