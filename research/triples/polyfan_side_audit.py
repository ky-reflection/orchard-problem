"""Unquotiented replay of the side offers and variable boundary prices."""

import csv
from collections import Counter
from itertools import product
from pathlib import Path

import polyfan_peak_audit as direct
from polyfan_peak_audit import require


def read():
    with Path(__file__).with_name("polyfan_side.csv").open(encoding="ascii") as source:
        reader = csv.reader(source)
        key, *labels = next(reader)
        columns = [tuple(map(int, t.split("/"))) for t in labels]
        require(key == "key" and len(columns) == len(set(columns)))
        table = {}
        for k, *values in reader:
            require(k not in table and len(values) == len(labels))
            table[k] = tuple(map(int, values))
    den = table.pop("den")
    for i, (p, r) in enumerate(columns):
        require(48 <= p <= 64 and r in (0, 3) and den[i] > 0)
        require(table["+flex"][i] * 2 == r * den[i] and table["xb"][i] <= 0)
        require(2 * den[i] + table["X"][i] + 4 * table["E"][i] > 0)
    for k, v in table.items():
        if k in ("A", "E", "owe", "cold", "heat") or k.startswith("+"):
            require(min(v) >= 0, k)
    return columns, den, table


def corners(data, w, f, fail):
    for i, j in direct.pairs(w):
        if not f[i]:
            continue
        for start, d in [(i, 1), (j, -1)]:
            s = direct.word(w, start, d)
            if s[:2] == "XR" and not fail(start, start - d):
                label = "Q" if fail(start + d, start + 2 * d) else s[2]
                data["+side" + label] -= 1
        if w[i] == w[j] == "R":
            codes = []
            bad = False
            for start, d in [(i, -1), (j, 1)]:
                label = "Q" if fail(start, start + d) else w[(start + d) % 6]
                codes.append(label)
                bad |= label not in "GR" or bool(fail(start + d, start + 2 * d))
            if bad:
                require(codes != ["G", "G"])
                data["+xext"] += 1
                data[direct.sk("+at", *codes)] -= 1


def main():
    original = {
        key: getattr(direct, key)
        for key in (
            "P4",
            "DEN",
            "TABLE",
            "COUNT",
            "USED",
            "local_rules",
            "star",
            "check",
        )
    }

    def star(w, f, flags, tag, ends):
        def extended(data, word, bits, labels, opposite, fail):
            original["local_rules"](data, word, bits, labels, opposite, fail)
            corners(data, word, bits, fail)
            for i, j in direct.pairs(word):
                if flags[i] == 1 and (labels[i] == "4") != (labels[j] == "4"):
                    live = j if labels[i] == "4" else i
                    ray = (live + 3) % 6
                    if labels[live] == "5":
                        data["+support"] -= 1
                    elif flags[live - 1] != flags[live]:
                        data["+support"] += 1
                    elif word[ray] == "X" and not (bits[ray - 1] or bits[ray]):
                        data["+support"] += 1
                    else:
                        data["+support"] -= 1
                if labels[i] != "1" or flags[i - 1] != 1 or flags[i] != 1:
                    continue
                if word[i - 3] == "X" and not (
                    fail(i + 2, i + 3) or fail(i + 3, i + 4)
                ):
                    if any(opposite[(i + step) % 6] == "0" for step in (-2, 2)):
                        data["+flex"] += 1
                else:
                    for other in (i - 1, j):
                        if labels[other] == "4":
                            data["+flex"] -= 1

        direct.local_rules = extended
        original["star"](w, f, flags, tag, ends)

    def compare(kind, data, *args, **kwargs):
        if kind == "G" and kwargs.get("turn") == -1:
            data["+support"] -= 2
        if kind == "X":
            regular_rays = sum(n for k, n in data.items() if k.startswith("e"))
            if regular_rays == 3 and data["E"] < 2:
                data["+flex"] -= 1
        original["check"](kind, data, *args, **kwargs)

    try:
        columns, direct.DEN, direct.TABLE = read()
        direct.P4 = tuple(p for p, _ in columns)
        direct.USED, direct.COUNT = set(), Counter()
        direct.star, direct.check = star, compare
        for a, b in product("XGRQH", repeat=2):
            if a == b == "G":
                continue
            row = Counter(["+side" + a, "+side" + b, direct.sk("+at", a, b)])
            row["+xext"] = -1
            direct.check("two sides", row)
        direct.main()
    finally:
        for key, value in original.items():
            setattr(direct, key, value)


if __name__ == "__main__":
    main()
