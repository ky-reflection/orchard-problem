"""Unquotiented replay of the side offers and variable boundary prices."""

import csv
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path

import polyfan_peak_audit as direct
from polyfan_peak_audit import require


def read(filename):
    with Path(__file__).with_name(filename).open(encoding="ascii") as source:
        reader = csv.reader(source)
        key, *labels = next(reader)
        if filename in ("narrow62.csv", "width62.csv"):
            require(labels == ["272/5/8"])
            columns = [(Fraction(272, 5), 8)]
        elif filename == "slope61.csv":
            require(labels == ["253/5/8", "272/5/8"])
            columns = [(Fraction(253, 5), 8), (Fraction(272, 5), 8)]
        elif filename == "intersections61.csv":
            require(labels == ["103/2/12"])
            columns = [(Fraction(103, 2), 12)]
        elif filename == "common61.csv":
            require(labels == ["51/17/2"])
            columns = [(51, Fraction(17, 2))]
        elif filename == "order61.csv":
            require(labels == ["595/11/19/4"])
            columns = [(Fraction(595, 11), Fraction(19, 4))]
        else:
            columns = [tuple(map(int, t.split("/"))) for t in labels]
        require(key == "key" and len(columns) == len(set(columns)))
        table = {}
        for k, *values in reader:
            require(k not in table and len(values) == len(labels))
            table[k] = tuple(map(int, values))
    den = table.pop("den")
    for i, (p, r) in enumerate(columns):
        require(
            48 <= p <= 64
            and (
                r in (0, 3)
                or (p == 48 and r in (4, 5))
                or (p in (54, 56) and r == 5)
                or (filename == "turn61.csv" and (p, r) in ((54, 6), (50, 7)))
                or (filename == "hinge61.csv" and (p, r) in ((54, 6), (48, 8)))
                or (filename == "centres62.csv" and (p, r) == (54, 6))
                or (filename == "four60.csv" and (p, r) == (48, 8))
                or (filename == "slope61.csv" and r == 8)
                or (filename in ("six62.csv", "intersections61.csv") and r == 12)
                or (filename == "common61.csv" and (p, r) == (51, Fraction(17, 2)))
                or (filename in ("narrow62.csv", "width62.csv") and (p, r) == (Fraction(272, 5), 8))
                or (p, r) == (Fraction(595, 11), Fraction(19, 4))
            )
            and den[i] > 0
        )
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


def rim_regular(data, w, labels, opposite, fail):
    for i, j in direct.pairs(w):
        if w[i] == w[j] == "R" and not fail(i, j):
            left = "Q" if fail(i - 1, i) else w[i - 1]
            right = "Q" if fail(j, j + 1) else w[(j + 1) % 6]
            data[direct.sk("tri", left, right)] += 1
        if w[i] == "X":
            sides = []
            for step in (1, -1):
                k = (i + step) % 6
                if fail(i, k):
                    sides.append("Q")
                elif k in opposite:
                    sides.append(labels[(k + step) % 6] + opposite[k])
                else:
                    sides.append("D")
            data[direct.sk("rim", *sides)] += 1


def rim_ordinary(w, sectors, data, valid, refine=None):
    choices = [
        valid if t == "G" else [("Q", "Q") if t == "Q" else ("D", "D")] for t in sectors
    ]
    for marks in product(*choices):
        row = data.copy()
        for i, j in direct.pairs(w):
            if w[i] != "R":
                continue
            sides = []
            for side, end, far in [(i, 0, j), (i - 1, 1, i - 2)]:
                tag = marks[side][end]
                if sectors[side] == "G":
                    tag += str(int(sectors[far] == "Q"))
                sides.append(tag)
            row[direct.sk("rim", *sides)] -= 1
        if refine:
            refine(w, sectors, row, marks)
        yield row


def main(
    rim=False, double=False, half=False, compact=False, order=False, boundary=False, corner=None
):
    original = {
        key: getattr(direct, key)
        for key in (
            "P4",
            "DEN",
            "TABLE",
            "COUNT",
            "USED",
            "ordinary",
            "good",
            "local_rules",
            "star",
            "check",
        )
    }

    def star(w, f, flags, tag, ends):
        if corner and not getattr(corner, "high", False) and "H" in w:
            return

        def extended(data, word, bits, labels, opposite, fail):
            original["local_rules"](data, word, bits, labels, opposite, fail)
            corners(data, word, bits, fail)
            if rim:
                rim_regular(data, word, labels, opposite, fail)
            if corner:
                corner.regular(data, word, labels, opposite, fail)
            if boundary:
                # At a single flag, count the two endpoint runs from the
                # adjacent flags and the tag for the end under consideration.
                for i, j in direct.pairs(word):
                    if flags[i] != 1:
                        continue
                    runs = []
                    for k, other in ((i, flags[i - 1]), (j, flags[j])):
                        if labels[k] == "4":
                            runs.append(2)
                        elif other == 1:
                            runs.append(5)
                        else:
                            runs.append(4 if labels[k] == "5" else 3)
                    low, high = sorted(runs)
                    if low == 2 and high >= 4:
                        data["restore"] += high + 1
                    elif low == 3 and high <= 4:
                        data["restore"] += 3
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
                if (getattr(corner, "crown", False) and word[i - 3] == "H"
                        and not any(bits)):
                    data["+crown"] += 1
                if getattr(corner, "per_ear", False) and "4" in (labels[i - 1], labels[j]):
                    hit = word[i - 3] == "X" and not (
                        fail(i + 2, i + 3) or fail(i + 3, i + 4)
                    )
                    multiplicity = (labels[i - 1], labels[j]).count("4")
                    if hit and multiplicity == 2:
                        data["+double"] += 1
                    else:
                        data["+pay"] += multiplicity if hit else -multiplicity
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
        if boundary and kind == "R":
            kwargs["base"] += Fraction(data.pop("restore", 0), 4)
        if half and kind == "R":
            # The independent orientation check subtracts 3 per medium
            # incidence at P=48. Restore half a unit of each deduction.
            kwargs["base"] += Fraction(kwargs["medium"], 2)
        if corner and kind == "R":
            key = "+restore" if getattr(corner, "per_ear", False) else "medium_restoration"
            data[key] -= kwargs["medium"]
        original["check"](kind, data, *args, **kwargs)

    try:
        columns, direct.DEN, direct.TABLE = read(
            corner.filename
            if corner
            else "boundary60.csv"
            if boundary
            else "order61.csv"
            if order
            else "compact60.csv"
            if compact
            else "half66.csv"
            if half
            else "double68.csv"
            if double
            else "polyfan_rim.csv"
            if rim
            else "polyfan_side.csv"
        )
        if corner:
            require(columns == corner.columns and not any(direct.TABLE["+support"]))
        if corner and not getattr(corner, "per_ear", False):
            direct.TABLE["medium_restoration"] = tuple(
                max(0, d * (4 * r - p + 32) // 8)
                for d, (p, r) in zip(direct.DEN, columns)
            )
        direct.P4 = tuple(p for p, _ in columns)
        direct.USED, direct.COUNT = set(), Counter()
        direct.star, direct.check = star, compare
        for a, b in product("XGRQH", repeat=2):
            if a == b == "G":
                continue
            row = Counter(["+side" + a, "+side" + b, direct.sk("+at", a, b)])
            row["+xext"] = -1
            direct.check("two sides", row)
        if rim:
            valid = set()

            def good():
                valid.update(original["good"]())
                return valid

            direct.good = good
            direct.ordinary = lambda: original["ordinary"](
                lambda w, sectors, data: rim_ordinary(w, sectors, data, valid)
                if not corner else corner.ordinary(w, sectors, data, valid)
            )
            for a, b, c in product("GXRHQ", repeat=3):
                keys = [direct.sk("tri", x, y) for x, y in ((a, b), (a, c), (b, c))]
                direct.check("triangle", Counter({k: -keys.count(k) for k in keys}))
        if corner:
            corner.replay(direct)
        else:
            direct.main()
    finally:
        for key, value in original.items():
            setattr(direct, key, value)


if __name__ == "__main__":
    main()
    main(rim=True)
    main(rim=True, double=True)
    main(rim=True, half=True)
    main(rim=True, compact=True)
    main(rim=True, order=True)
    main(rim=True, boundary=True)
