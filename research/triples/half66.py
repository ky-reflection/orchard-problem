"""The P=48, lambda=5/2 column for a large primary. See chords66.md."""

from fractions import Fraction
from itertools import combinations
from math import isqrt
from pathlib import Path

import audit72 as audit
import polyfan_flex_boxes as boxes
import polyfan_rim as rim
import polyfan_side as side
from audit_120 import check
from side_boxes_audit import masks

TABLE = Path(__file__).with_suffix(".csv")
COLUMNS = ((48, 5),)


def rows():
    for name, row, c, s in rim.rows():
        if name.startswith("R "):
            _, word, fail, flags, marks, *_ = name.split()
            for i in range(6):
                if flags[i] == "1" and {marks[i], marks[(i + 1) % 6]} == {"4", "5"}:
                    c += 8
        yield name, row, c, s


def small():
    # Equality near the grid bound, for D=-6 up to v=20 and D=0 at 19.
    for v in (8, 10, 12, 14, 16, 18, 19, 20):
        j = (v + 12) // 2
        check((j - 1) ** 2 + 3 < 12 * v)
        for x in range(2, j):
            for y in range(x, (j - x) // 2 + 1):
                z = j - x - y
                for total in range(j):
                    box = [
                        (a, b, total - a - b)
                        for a in range(x)
                        for b in range(y)
                        if 0 <= total - a - b < z
                    ]
                    for cells in combinations(box, v):
                        deg = boxes.degrees(set(cells))
                        if sum(d * w for d, w in deg.items()) == 6 * v - 2 * j:
                            check(deg[5] <= (0 if v == 19 else 2))
    for v in range(8, 21):
        j = isqrt(12 * v - 4) + 1
        check(6 * v - 12 * j + 66 <= (-6 if v != 19 else 0))
        if v == 20:
            check(6 * v - 12 * j + 66 == -6)
    # Verify that all pieces on a curve of size <=20 and size >=19
    # have D <= -12, and D=-12 forces j<=17.
    for m in range(12, 21):
        for kind, z, cells in boxes.domains(m):
            if kind == "pair":
                # Include D=-12 in the lift, one step beyond domains().
                max_j = (z * (z - 5) // 2 + 13) // 2
                check(max_j < 4 * z)
                cells = [
                    (q, q + d, -2 * q - d)
                    for q in range((max_j - 1) // 2)
                    for d in range(3, z - 2)
                ]
            if len(cells) < 19:
                continue
            A, B, C = [list(masks(col)) for col in zip(*cells)]
            for a, X in A:
                for b, Y in B:
                    if (X & Y).bit_count() < 19:
                        continue
                    for c, Z in C:
                        v = (X & Y & Z).bit_count()
                        if kind == "pair":
                            v = min(v, z * (z - 5) // 2)
                        j = a + b + c
                        if v >= 19:
                            check(v <= 2 * j - 13)
                            if v == 2 * j - 13:
                                check(j <= 17)


def verify():
    side.audit(rows, TABLE, COLUMNS)
    den, t = side.read(TABLE, COLUMNS)
    f = audit.defect(66)
    demand = (
        66 * 65 - 2 * f - Fraction(t["X"][0] * f + t["E"][0] * (4 * f - 12), den[0])
    )
    check(demand == Fraction(11022, 17) > 648)
    small()
    print("PASS price 5/2 at 66", demand)


if __name__ == "__main__":
    verify()
