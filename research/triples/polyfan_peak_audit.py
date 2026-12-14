"""Independent unquotiented audit of polyfan_peak.csv, without importing a generator."""

import csv
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path


def require(test, *detail):
    if not test:
        raise ValueError(detail)


def read():
    with Path(__file__).with_name("polyfan_peak.csv").open(encoding="ascii") as f:
        rows = csv.reader(f)
        top, *prices = next(rows)
        require(top == "4p")
        p = tuple(map(int, prices))
        require(p == (48,))
        table = {}
        for key, *amounts in rows:
            require(key not in table and len(amounts) == len(p), key)
            table[key] = tuple(map(int, amounts))
    den = table.pop("den")
    require(min(den) > 0)
    for key, amounts in table.items():
        if key in {"E", "A", "heat", "cold", "owe"} or key.startswith("+"):
            require(min(amounts) >= 0, key)
    for key, expected in (
        ("X", "-42/11"), ("E", "373/22"), ("A", "35"),
    ):
        got = [Fraction(v, d) for v, d in zip(table[key], den)]
        require(got == list(map(Fraction, expected.split())), key)
    require(max(table["xb"]) <= 0)
    return p, den, table


P4, DEN, TABLE = read()
COUNT = Counter()
USED = set()


def check(kind, keys, base=0, charged=0, turn=0, small=0, medium=0):
    COUNT[kind] += 1
    USED.update(keys)
    data = [(TABLE[k], n) for k, n in keys.items() if n]
    for j, p in enumerate(P4):
        got = sum(values[j] * n for values, n in data)
        # Twice the original charge unit per fourth of price.
        need8 = DEN[j] * (8 * base + 2 * p * charged + 2 * (p - 28) * turn
                         - 4 * small - (p - 24) * medium)
        require(8 * got >= need8, kind, keys, p, got, need8)


def sk(prefix, a, b):
    return prefix + ("-" if prefix == "e" else "").join(sorted((a, b)))


def word(w, i, step=1):
    return "".join(w[(i + k * step) % len(w)] for k in range(len(w)))


def pairs(w):
    return [(i, (i + 1) % len(w)) for i in range(len(w))]


def good():
    valid = set()
    for letters in product("RG", repeat=6):
        w = "".join(letters)
        if "R" not in w:
            continue
        r = max(len(word(w, i).split("R")[0]) for i in range(6))
        data = Counter()
        for i, j in pairs(w):
            if w[i] != "R":
                continue
            if w[j] == "R":
                def tag(ray):
                    if ray[1] == "R":
                        return "3" if r == 3 else "0"
                    if ray[2] == "R":
                        return "2"
                    return "5" if r == 4 else "1" if r == 3 else "4"

                a, b = tag(word(w, i, -1)), tag(word(w, j))
                data[sk("g", a, b)] += 1
                valid.add((a, b))
            if w[i - 1] == w[j] == "G":
                def label(d):
                    return "2" if w[(i + 2 * d) % 6] == "R" else "1" if r >= 3 else "4"

                data[sk("m", label(1), label(-1))] += 1
        if r <= 2:
            check("G", data, base=6)
        else:
            check("G", data, charged=1, turn=r - 4)
    return valid


def ordinary(refine=None):
    # G, F, D and J give the exterior opposite an RR triangle.
    # T means a triangle with a nonregular neighbor, Q a failure.
    for w in product("RHX", repeat=4):
        choices = ["QGFDJ" if w[i] == w[j] == "R" else "QT" for i, j in pairs(w)]
        for s in product(*choices):
            q = s.count("Q")
            if any(w[i] == "X" and "Q" not in (s[i - 1], s[i]) for i in range(4)):
                continue
            if not q and "H" not in w and any("F" not in s[k::2] for k in (0, 1)):
                continue
            data = Counter(X=1, A=w.count("H"), E=q)
            for i, j in pairs(w):
                if s[i] in "GFDJ" and s[i - 1] == s[j] == "Q":
                    data["xb"] += 1
                if s[i] == "G":
                    def letter(c):
                        return {"Q": "Q", "G": "0", "F": "1"}.get(c, "D")
                    data[sk("zz", letter(s[i-1]), letter(s[j]))] += 1
                if s[i] == "Q":
                    if q >= 2 and {w[i], w[j]} in ({"R", "H"}, {"R", "X"}):
                        data["+arctic"] -= 1
                    if (w.count("R") == 4 and q == 1 and s[(i+2)%4] == "G"
                            and s[i-1] in "GD" and s[j] in "GD"):
                        data["+xext"] += 1
                    if w[i] == w[j] == "X":
                        data["+opp"] -= 1
                    if w[i] == w[j] == "R":
                        if "H" in w or "X" in w or q >= 2 or s[(i + 2) % 4] == "F":
                            data["+opp"] -= int(s[i - 1] != "Q") + int(s[j] != "Q")
                            data["+xext"] -= 1
                if w[i] == "X":
                    if q == 1 and "H" not in w:
                        data["owe"] += 1
                    if q >= 2:
                        data["owe"] -= 1
                if w[i] == "R":
                    def edge(c, x, z):
                        if c == "T":
                            return x
                        if c == "G":
                            return "R0@" + str(int(z == "Q"))
                        return {"F": "R1", "D": "R2", "J": "RJ", "Q": "Q"}[c]

                    a = edge(s[i - 1], w[i - 1], s[i - 2])
                    b = edge(s[i], w[j], s[j])
                    data[sk("e", a, b)] += 1
                    if {a, b} == {"Q", "R0@0"} and q >= 2:
                        data["+freeze"] -= 1
                        data["+freeze3"] -= 1
                    simple = {side.split("@")[0] for side in (a, b)}
                    if simple == {"Q", "R0"} and q >= 2:
                        data["cold"] -= 1
                    if simple == {"R0", "R1"} and q:
                        data["cold"] -= 1
            if refine is None:
                check("X", data)
            else:
                for row in refine(w, s, data):
                    check("X", row)


def tags(w, flags):
    result = []
    for i in range(6):
        sides = {flags[i - 1], flags[i]}
        if w[i] != "G":
            result.append("-")
        elif sides == {0}:
            result.append("03")
        elif 1 not in sides:
            result.append("2")
        elif 0 in sides:
            result.append("145")
        else:
            result.append("14")
    return product(*result)


def local_rules(data, w, f, tag, opposite, fail):
    for i, j in pairs(w):
        if w[i] == "X":
            if f[i - 1] and f[i]:
                data["+arctic"] -= (w[i - 1] + w[j]).count("R")
            for step in (-1, 1):
                seq = word(w, i, step)
                blocked = [fail(i + step * a, i + step * (a + 1)) for a in range(6)]
                if blocked[5] and not blocked[0]:
                    if seq[5] == "R" and seq[4] in "RG" and not blocked[4]:
                        if seq[1] != "R" or seq[2] not in "GR" or any(blocked[1:4]):
                            data["+xext"] -= 1
                elif not blocked[5] and not blocked[0] and seq[1] == seq[5] == "R":
                    if seq[2] != "G" or blocked[4]:
                        continue
                    if opposite[(i + step) % 6] == "1":
                        continue
                    if seq[4] == "G" and opposite[(i - step) % 6] == "0":
                        continue
                    if (seq[4] not in "GR" or blocked[3] or seq[3] not in "GR"
                            or seq[3] == "R" and tag[(i + 2 * step) % 6] not in "35"):
                        data["+xext"] -= 1
                        break
        if not f[i] or "H" in (w[i], w[j]):
            continue

        # Six letters read starting at the two rays of the failure.
        a, b, p, m, n, q = word(w, i)
        if a == b == "R" and (p not in "GR" or q not in "GR" or any(f[h] for h in (j, (j+1)%6, i-1, i-2))):
            data["+xext"] -= 1


def caps():
    for key in ("+opp", "+xext", "+arctic"):
        check("caps", Counter({"E": 3, key: -5}))


def star(w, f, flags, tag, ends):
    broken = {frozenset((i, j)) for i, j in pairs(w) if f[i]}

    def fail(i, j):
        return int(frozenset((i % 6, j % 6)) in broken)

    # One bit per triangular RR edge with G and X apices. The index
    # is the position of the other R, not that of the ordinary apex.
    tagged = []
    for i in range(6):
        if w[i] == "R" and w[i - 1] == "G" and w[(i + 1) % 6] == "X" and not fail(i, i + 1):
            tagged.append(i)
        if w[i] == "R" and w[i - 1] == "X" and w[(i + 1) % 6] == "G" and not fail(i, i - 1):
            tagged.append(i)

    def ray(i, d):
        return w[(i + d) % 6]

    def code(i, d):
        if fail(i, i + d):
            return "Q"
        if ray(i, d) != "R":
            return ray(i, d)
        if fail(i + d, i + 2 * d):
            return "R1"
        if ray(i, 2 * d) == "G":
            return "R0"
        return "RJ" if ray(i, 2 * d) == "X" else "R2"

    def rr_mark(i):
        if tag[i] == "4" and any(c == 1 and g != "4" for c, g in (
            (flags[i - 1], tag[i - 1]), (flags[i], tag[(i + 1) % 6])
        )):
            return "6"
        return tag[i]

    for bits in product("01", repeat=len(tagged)):
        opposite = dict(zip(tagged, bits))
        data = Counter(E=len(broken), A=w.count("H"))
        small = medium = large = 0
        for i, j in pairs(w):
            if flags[i] == 1 and "4" in (tag[i], tag[j]) and tag[i] != tag[j]:
                z = i if tag[i] != "4" else j
                if w[z - 1] == w[(z + 1) % 6] == "G" and flags[z - 1] == flags[z] == 1:
                    large += 1
                elif tag[z] == "5":
                    medium += 1
                else:
                    small += 1
                x = (z + 3) % 6
                if w[x] == "X" and not fail(x, x - 1) and not fail(x, x + 1):
                    data["+earX"] += 1
                else:
                    data["+earX"] -= 1
            if w[i - 1] == w[i] == w[j] == "R" and not f[i - 1] and not f[i]:
                if (not broken and ray(i, 3) == "R" and {ray(i, -2), ray(i, 2)} == {"G", "X"}):
                    data["+fork"] += 1
                else:
                    data["+fork"] -= 1
            if w[i] == w[j] == "R" and not f[i] and f[i - 1] and f[j]:
                data["+stripe"] -= 2
            if w[i] == "G":
                if flags[i - 1] and flags[i]:
                    labels = ["4" if a == 1 and tag[i] == "4" else str(a)
                              for a in (flags[i - 1], flags[i])]
                    data[sk("m", *labels)] -= 1
                    if set(labels) == {"2", "4"} and rr_mark(i) == "6":
                        data["live24"] -= 1
                for sign in (-1, 1):
                    def blocked(a):
                        return fail(i + a * sign, i + (a + 1) * sign)

                    seq = word(w, i, sign)
                    if seq == "GRXRXR" and len(broken) == 1 and blocked(3) and tag[i] == "3":
                        data["cold"] += 1
                    if (seq == "GRXRXR" and len(broken) == 1 and blocked(3)
                            and opposite[(i + sign) % 6] == opposite[(i - sign) % 6] == "0"):
                        data["+freeze"] += 1
                        if tag[i] == "3":
                            data["+freeze3"] += 1
                    if (tag[i] == "3" and seq[2] == "R" and seq[4] == "X"
                            and not blocked(1) and not blocked(4)):
                        data["heat"] += 1
            elif w[i] == "X":
                if w[j] == "X" and f[i] and not f[i - 1] and not f[j]:
                    data["+opp"] += 1
                sides = []
                for d in (-1, 1):
                    s = code(i, d)
                    if s == "R0":
                        s += "@" + opposite[(i + d) % 6]
                    sides.append(s)
                data[sk("e", *sides)] -= 1
            elif w[i] == "R" and "G" in (w[i - 1], w[j]):
                d = 1 if w[j] == "G" else -1
                mark = rr_mark((i + d) % 6)
                x = (i - d) % 6
                other = w[x]
                bad = fail(i - 2 * d, i - 3 * d)
                if fail(i, x):
                    other = "Q" + str(bad)
                elif other == "G":
                    other = "G" + rr_mark(x)
                elif other == "X":
                    other += str(fail(x, x - d))
                if mark == "5" and other == "R":
                    data["+stripe"] += 2 * fail(x, x - d) - 1
                if mark == "1" and (other == "X1" or other == "R" and bad):
                    data["heat"] -= 1
                if other == "X0":
                    if mark == "1" and (broken or "H" in w):
                        data["+freeze3"] -= 1
                        data["cold"] -= 1
                    if mark in "01246" and not broken and "H" in w:
                        data["+freeze"] -= 1
                a, b = sorted(("G" + mark, other))
                stem = "a" + a + b + str(int(bool(broken)))
                local = stem
                if other[0] == "X":
                    next_side = code(x, -d)
                    local += "@" + opposite[i] + {"Q": "Q", "R0": "0", "R1": "1"}.get(next_side, "D")
                data[local] += 1
                if other == "X0":
                    # Check even the extra choices allowed by the first verifier.
                    for extra in "01D":
                        ends.add((local[:-1] + extra, stem, a, b))
                else:
                    ends.add((local, stem, a, b))
        data["+arctic"] += data["+freeze"]
        local_rules(data, w, f, tag, opposite, fail)
        check("R", data, base=6, turn=-large, small=small, medium=medium)


def regular():
    ends = set()
    for letters in product("GXRH", repeat=6):
        w = "".join(letters)
        if any(w[i] == "G" and {w[i - 1], w[j]} - {"G", "R"} for i, j in pairs(w)):
            continue
        masks = [(0,) if "G" in (w[i], w[j]) else (1, 0) for i, j in pairs(w)]
        options = [(1, 2) if w[i] == w[j] == "G" else (0,) for i, j in pairs(w)]
        for f in product(*masks):
            if not any(f) and "X" not in w and "H" not in w:
                continue
            for flags in product(*options):
                for tag in tags(w, flags):
                    # A live G between two single flags requires the two
                    # sectors flanking the opposite ray to agree.
                    if any(f[i - 1] != f[i] and tag[i - 3] == "1"
                           and flags[i - 4] == flags[i - 3] == 1 for i in range(6)):
                        continue
                    star(w, f, flags, tag, ends)
    return ends


def links(ends, allowed):
    for (ka, a, g, t), (kb, b, h, u) in product(sorted(ends), repeat=2):
        if t[0] != u[0]:
            continue
        if t[0] == "X" and (ka[-2] != u[-1] or kb[-2] != t[-1]):
            continue
        orderings = [(h, u)] if u[0] != "G" else [(h, u), (u, h)]
        for first, other in orderings:
            left = g[1] + first[1]
            main_pair = left.replace("6", "4")
            if tuple(main_pair) not in allowed:
                continue
            if g == first == "G5":
                if t == other == "Q0" or t[0] == "X" and "0" in (a[-1], b[-1]):
                    continue
            data = Counter([ka, kb, sk("g", *main_pair)])
            data["live24"] -= int(set(left) == {"2", "6"})
            if t[0] == "G":
                right = t[1] + other[1]
                second_pair = right.replace("6", "4")
                if tuple(second_pair) not in allowed:
                    continue
                data[sk("g", *second_pair)] += 1
                data["live24"] -= int(set(right) == {"2", "6"})
            if t[0] == "X":
                data[sk("zz", ka[-1], kb[-1])] += 1
                if t == other == "X1":
                    data["xb"] += 1
                if a[-1] == b[-1] == "1":
                    times = int(g[1] in "03" and u == "X0") + int(first[1] in "03" and t == "X0")
                    data["+freeze"] += times
                    data["+arctic"] += times
            check("edges", Counter({k: -n for k, n in data.items()}))


def high_lines():
    # Minimize j by ranging over the off-line chain count instead.
    # Taking v off-line chains and two on the line is feasible for
    # the relaxed constraints, so larger off-line counts cannot help.
    count = 0
    for size in range(4, 14):
        cap = size * (89 - size) // 2
        for v in range(8, cap + 1):
            least = (2 * v + size - 3) // (size - 2)
            j = min(o + max(2, (2 * v + o - 1) // o) for o in range(least, v + 1))
            j = max(j, 6 if v == 3 else 7)
            for k, p4 in enumerate(P4):
                e = TABLE["E"][k]
                amount = (TABLE["X"][k] + 4 * e) * (size * (size - 1) // 2)
                amount += 4 * e * (size - 3) - 2 * size * TABLE["A"][k]
                cost = 4 * (6 * v - 42) - p4 * (j - 9)
                require(4 * v * amount > cap * DEN[k] * max(0, cost), p4, v, size)
                count += 1
    print("PASS independent high-line budget", count, "integer comparisons")


def closing_grid():
    # Abstract incidence check. H denotes the putative extra point.
    lines = {
        "A": {"z", "a", "b"}, "V": {"x", "b", "c"}, "W": {"y", "c", "d"},
        "B": {"z", "d", "e"}, "C": {"x", "e", "H"}, "D": {"y", "a", "H"},
    }
    points = []
    for left, right in product("AWC", "BVD"):
        common = lines[left] & lines[right]
        require(len(common) == 1, left, right, common)
        points.extend(common)
    require(len(set(points)) == 9)


def fork_paths():
    # Build straight continuations from consecutive neighbors.
    # B is A prime, Y is X prime, P is O prime and W is V prime.
    for mirror in (False, True):
        orders = {
            "D": "AJKLXO", "K": "BLDJYP" if mirror else "BJDLYP",
            "O": "XDAV", "A": "VODJ",
            "X": "ODL", "Y": "PKJ" if mirror else "PKL",
        }
        if mirror:
            orders.update(P="YKBW", B="WPKL", J="ADKY", L="BKDX")
            paths = ["ODKP", "VAJYPW", "WBLXOV"]
        else:
            orders.update(L="XDKY")
            paths = ["ODKP", "OXLYP"]
        continuation = {}
        for center, seq in orders.items():
            distance = 2 if center in "XY" else 3
            for x, y in zip(seq, seq[distance:]):
                continuation[x, center] = y
                continuation[y, center] = x
        for seq in paths:
            for x, c, y in zip(seq, seq[1:], seq[2:]):
                require(continuation[x, c] == y, seq, x, c, y)
        require(paths[1][0] == paths[-1][-1] if mirror else paths[1][0] == "O")
        require(paths[1][-1] == paths[-1][0] if mirror else paths[1][-1] == "P")


def main():
    fork_paths()
    closing_grid()
    valid = good()
    ordinary()
    ends = regular()
    links(ends, valid)
    caps()
    require(USED == set(TABLE), set(TABLE) - USED, USED - set(TABLE))
    print("PASS all orientations", dict(COUNT), len(ends), "end types",
          len(P4) * sum(COUNT.values()), "integer comparisons")
    high_lines()


if __name__ == "__main__":
    main()
