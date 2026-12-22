"""Replay the single offer, pivot windows and unpruned joint options at 39."""

from itertools import product

import audit_narrow62 as prev
import polyfan_side_audit as side
from audit_120 import check


class Audit(prev.Audit):
    filename = "width62.csv"

    def ordinary(self, w, s, data, valid):
        if s.count("Q") == 2 and any(s[j] == s[j - 1] == "G" for j in range(4)):
            check(data["+freeze3"] == -2)
            data["+freeze3"] += 1
        yield from super().ordinary(w, s, data, valid)


def replay():
    prev.primary(39, 1328)
    prev.primary(39, 1570, 60)
    check(prev.pack(39) == 246)
    for a in range(29, 33):
        peak = 0
        for k in range(a - 23, 10):
            limit = 62 * 61 + 58 - 3 * 39 * 23 + k * (3 * a - 2 * k - 1)
            for (u, d, p), (v, e, q) in product(prev.alt.joint.budgets(62, 39),
                                                prev.alt.joint.budgets(62, a)):
                if 6 * (u + v) > limit:
                    continue
                if a == 32 and 2 * (d + e) > 30 * 38 + 23 * 31 + 58 - 30 * 23:
                    continue
                peak = max(peak, p + q)
                check(p + q <= 396 or q <= 108)
        check(peak == (366, 378, 396, 402)[a - 29])
    print("PASS forward budgets at 39")


if __name__ == "__main__":
    side.main(rim=True, corner=Audit())
    replay()
