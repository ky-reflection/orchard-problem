"""Check the transferred offer from the failing ray in both orientations."""

import audit_rays65
import polyfan_side_audit as side
from audit_120 import check


class Audit(audit_rays65.Audit):
    filename = "turn61.csv"
    columns = [(50, 7), (54, 6), (48, 3)]
    turn = True

    def ordinary(self, w, s, data, valid):
        if s.count("Q") == 2 and any(s[j] == s[j-1] == "G" for j in range(4)):
            check(data["+freeze3"] == -2)
            data["+freeze3"] += 1
        if s.count("Q") > 1 or w.count("R") < 4:
            for i, sector in enumerate(s):
                if sector == "D":
                    data["+turn"] -= int(s[i-1] == "Q") + int(s[(i+1) % 4] == "Q")
        yield from super().ordinary(w, s, data, valid)

    def regular(self, row, w, labels, opposite, fail):
        super().regular(row, w, labels, opposite, fail)
        value = 0
        for i in range(6):
            for d in (-1, 1):
                V, a, u, b, z, c = [(i + d * j) % 6 for j in range(6)]
                if w[V] != "G":
                    continue
                if labels[V] == "3" and w[u] == "R" and w[z] == "X":
                    value += int(not fail(a, u) and not fail(z, c))
                if labels[V] != "1" or w[a] != "R" or fail(a, u):
                    continue
                if w[u] == "X":
                    value -= int(fail(u, b) or fail(b, z))
                if w[u] == "R" and fail(b, z):
                    value -= int(w[b] != "X" or fail(u, b))
        row["+turn"] = value


if __name__ == "__main__":
    side.main(rim=True, corner=Audit())
