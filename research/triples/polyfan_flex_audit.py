"""Independent orientation audit using the direct enumerator of polyfan_peak_audit.

This imports no star generator or proposal code. The only added inputs are
the original six rays with flags and the signed flex prices.
"""
import csv
from collections import Counter
from fractions import Fraction
from pathlib import Path

import polyfan_peak_audit as direct
from polyfan_peak_audit import require


def read():
    with Path(__file__).with_name("polyfan_flex.csv").open(encoding="ascii") as source:
        reader = csv.reader(source)
        require(next(reader) == ["lambda", "1", "6/5", "5/4", "3/2"])
        table = {}
        for key, *values in reader:
            require(key not in table and len(values) == 4, key)
            table[key] = tuple(map(int, values))
    den = table.pop("den")
    require(min(den) > 0)
    for key, amounts in table.items():
        if key in {"E", "A", "heat", "cold", "owe"} or key.startswith("+"):
            require(min(amounts) >= 0, key)
    require(max(table["xb"]) <= 0)
    for key, expected in (
        ("+flex", "1 6/5 5/4 3/2"),
        ("X", "-11/3 -196/55 -651/188 -113/32"),
        ("E", "50/3 365/22 778/47 265/16"),
        ("A", "35 35 35 35"),
    ):
        got = [Fraction(v, d) for v, d in zip(table[key], den)]
        require(got == list(map(Fraction, expected.split())), key)
    return den, table


def main():
    # Retain the independent orientation and edge checks. Add the flex
    # contribution before the price comparison in this run only.
    original = {key: getattr(direct, key) for key in
                ("P4", "DEN", "TABLE", "COUNT", "USED", "local_rules", "star", "check")}

    def star(w, f, flags, tag, ends):
        def extended(data, word, bits, labels, opposite, fail):
            original["local_rules"](data, word, bits, labels, opposite, fail)
            for i, j in direct.pairs(word):
                if labels[i] != "1" or flags[i - 1] != 1 or flags[i] != 1:
                    continue
                if word[i - 3] == "X" and not (fail(i + 2, i + 3) or fail(i + 3, i + 4)):
                    if any(opposite[(i + step) % 6] == "0" for step in (-2, 2)):
                        data["+flex"] += 1
                else:
                    for other in (i - 1, j):
                        if labels[other] == "4":
                            data["+flex"] -= 1

        direct.local_rules = extended
        original["star"](w, f, flags, tag, ends)

    def compare(kind, data, *args, **kwargs):
        if kind == "X":
            regular_rays = sum(n for k, n in data.items() if k.startswith("e"))
            if regular_rays == 3 and data["E"] < 2:
                data["+flex"] -= 1
        original["check"](kind, data, *args, **kwargs)

    try:
        direct.P4 = (48,) * 4
        direct.DEN, direct.TABLE = read()
        direct.USED, direct.COUNT = set(), Counter()
        direct.star, direct.check = star, compare
        direct.main()
    finally:
        for key, value in original.items():
            setattr(direct, key, value)


if __name__ == "__main__":
    main()
