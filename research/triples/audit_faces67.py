"""Independent, oriented replay of the boundary inequalities in faces67.csv."""

from collections import Counter
from itertools import product

import audit_corner68 as corner
import polyfan_side_audit as side
from audit_120 import check


def entry(prefix, left, right):
    return prefix + "_" + "_".join(sorted([left, right]))


class Audit(corner.Audit):
    filename = "faces67.csv"
    columns = [(50, 3), (48, 5)]
    high = False
    corner_count = 318

    def __init__(self):
        super().__init__()
        self.corners = set()
        self.allowed = set()

    def record(self, row, t, a, b):
        if a[0] == "H" or b[0] == "H":
            return
        self.corners.add((t, a, b))
        row[entry("s_" + t, a, b)] += 1

    def ordinary(self, w, s, data, valid):
        self.allowed.update(valid)
        yield from corner.ordinary(w, s, data, valid, self.marked, self.high)

    def marked(self, w, sectors, row, marks):
        if getattr(self, "per_ear", False) and w.count("R") == 3 and sectors.count("Q") <= 1:
            # The generic X check below subtracts one. Cancel that offer
            # unless both endpoint marks can be live at a common claimant.
            possible = False
            for i, j in enumerate((1, 2, 3, 0)):
                if sectors[i] == sectors[j] == "G":
                    if set((marks[i][1], marks[j][0])) <= {"1", "5"}:
                        possible = True
            if not possible:
                row["+flex"] += 1

        def describe(j, end):
            c = sectors[j]
            if c == "T":
                return w[(j + 1 - end) % 4]
            if c == "G":
                far = (j + 1 if end == 0 else j - 1) % 4
                return "g" + marks[j][end] + str(int(sectors[far] == "Q"))
            return {"F": "1", "Q": "Q", "D": "2", "J": "J"}[c]

        for i, a in enumerate(w):
            if a == "R":
                row[entry("r", describe(i - 1, 1), describe(i, 0))] -= 1
            if sectors[i] != "Q":
                continue
            left, right = i, (i + 1) % 4
            prev, after = (i - 1) % 4, (i + 2) % 4

            def outer(j, h, k, end):
                if sectors[k] == "Q":
                    return w[j] + "Q"
                if w[j] != "R" or w[h] != "R":
                    return w[j] + w[h]
                code = describe(k, end)
                return "RR" + ("0" + code[1] if code.startswith("g") else code)

            unique = sectors.count("Q") == 1 and w.count("R") == 4
            t = "Xo" if unique and sectors[after] != "F" else "X"
            self.record(row, t, outer(left, prev, prev, 1), outer(right, after, right, 0))

    def regular(self, row, w, labels, opposite, fail):
        super().regular(row, w, labels, opposite, fail)

        def apex(b, c):
            if fail(b, c):
                return "1"
            return {"X": "J", "R": "2", "H": "2", "G": "g" + labels[c]}[w[c]]

        for i, a in enumerate(w):
            if a == "X":
                ends = []
                for d in (-1, 1):
                    b, c = (i + d) % 6, (i + 2 * d) % 6
                    if fail(i, b):
                        ends.append("Q")
                    elif w[b] in "XH":
                        ends.append(w[b])
                    else:
                        tag = apex(b, c)
                        if tag.startswith("g"):
                            tag += opposite[b]
                        ends.append(tag)
                    p, q = (i - d) % 6, (i - 2 * d) % 6
                    if (
                        w[p] == w[b] == "R" and w[q] == "X" and w[c] == "G"
                        and not any((fail(p, q), fail(p, i), fail(i, b)))
                        and opposite[b] == "0"
                    ):
                        row["+strong"] += 1
                        row["+xext"] += 1
                row[entry("r", *ends)] += 1
            j = (i + 1) % 6
            if not fail(i, j) and (w[i], w[j]) != ("R", "R"):
                continue
            sides = []
            for start, sign in ((i, -1), (j, 1)):
                v, b, c, d, e, other = [(start + k * sign) % 6 for k in range(6)]
                if fail(v, b):
                    code = "Q"
                elif w[b] == "G":
                    code = "G" + labels[b]
                    if fail(i, j) and labels[b] == "5":
                        code += str(fail(d, e))
                elif fail(i, j) and w[v] == "X" and w[b] == "R":
                    tag = apex(b, c)
                    code = "R" + tag.replace("g", "0")
                elif (
                    fail(i, j) and w[v] == "R" and w[b] == "X"
                    and w[c] == "R" and w[d] == "G" and not fail(b, c)
                    and opposite[c] == "0"
                ):
                    code = "X!"
                else:
                    code = w[b]
                sides.append(w[v] + code if fail(i, j) else code)
            if fail(i, j):
                self.record(row, "R", *sides)
            else:
                row[entry("t", *sides)] += 1

    def replay(self, direct):
        super().replay(direct)
        check(len(self.allowed) == 11)
        sides = [(x, x) for x in ("Q", "R", "X")]
        if self.high:
            sides.append(("H", "H"))
        sides.extend(("G" + x, "G" + y) for x, y in self.allowed)
        for (a, b), (c, d), (e, f) in product(sides, repeat=3):
            data = Counter()
            for x, y in ((a, f), (b, c), (d, e)):
                data[entry("t", x, y)] -= 1
            direct.check("marked triangles", data)

        def join(u, v):
            if u[2][0] != v[0][0] or v[1][0] != u[0][0]:
                return False
            a, b = u[2][1:], v[1][1:]
            if a.startswith("G") and b.startswith("G"):
                return (a[1], b[1]) in self.allowed and (a, b) != ("G50", "G50")
            if (a, b) in (("X!", "X"), ("X", "X!")):
                return True
            return a == b and a != "X!"

        names = {}
        adjacent = {}
        for v in self.corners:
            t, a, b = v
            check((t, b, a) in self.corners)
            names[v] = entry("s_" + t, a, b)
            row = Counter({"E": 3, names[v]: -5})
            if t == "R":
                number = (a[0] + b[0]).count("X")
                if number:
                    row["+opp" if number == 2 else "+arctic"] -= 5
            elif t == "Xo":
                row.update({k: -5 for k in ("+strong", "+bend", "+allg", "+xext")})
            if getattr(self, "turn", False) and t.startswith("X"):
                row["+turn"] -= 5 * (int(a == "RR2") + int(b == "RR2"))
            direct.check("long corners", row)
            adjacent[v] = {u for u in self.corners if join(v, u)}

        # Use both directed paths between a pair of opposite corners.
        # All cyclic starting positions and both traversal orders occur.
        prev = {u: set() for u in self.corners}
        for a, links in adjacent.items():
            for b in links:
                prev[b].add(a)
        for a, c in product(self.corners, repeat=2):
            if a[0] == c[0] == "Xo":
                continue
            for b, d in product(adjacent[a] & prev[c], adjacent[c] & prev[a]):
                if b[0] == d[0] == "Xo":
                    continue
                row = Counter()
                for v in (a, b, c, d):
                    row[names[v]] -= 1
                direct.check("all quadrilaterals", row)
        check(len(set(names.values())) == self.corner_count and direct.COUNT["all quadrilaterals"] > 0)
        print("PASS oriented faces", len(names), "corners", direct.COUNT["all quadrilaterals"], "walks")


if __name__ == "__main__":
    side.main(rim=True, corner=Audit())
