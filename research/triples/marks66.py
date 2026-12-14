"""Endpoint accounting at (66,46). See marks66.md."""

from itertools import combinations
from math import isqrt

import audit72 as audit
import exclusive68 as ex
import middle60
import polyfan_flex_boxes as boxes
from audit_120 import check


def peak_boxes():
    # Enumerate with deletions of extremal rows. At price 72 the grid
    # inequality forces at least 51 cells.
    low = next(
        v for v in range(24, 62) if 6 * v - 12 * (1 + isqrt(12 * v - 4)) + 66 >= 72
    )
    seen = set()
    for kind, z, cells in boxes.domains(29):
        if (kind, z) not in (
            ("rank", 42),
            ("split", (11, 18, 0)),
            ("split", (11, 18, 1)),
        ):
            continue
        check(len(cells) <= 61)
        todo = [frozenset(cells)]
        visited = set()
        while todo:
            box = todo.pop()
            if box in visited or len(box) < low:
                continue
            visited.add(box)
            width = 0
            for i, col in enumerate(zip(*box)):
                a, b = min(col), max(col)
                width += b - a + 1
                for cut in (a, b):
                    todo.append(frozenset(v for v in box if v[i] != cut))
            if 6 * len(box) - 12 * width + 66 < 72:
                continue
            check((len(box), width) == (55, 27))
            deg = boxes.degrees(box)
            check(sum(k * v for k, v in deg.items()) == 6 * 55 - 2 * 27)
            sites = [
                v
                for v in box
                if sum(tuple(i + j for i, j in zip(v, w)) in box for w in boxes.MOVES)
                == 5
            ]
            check(len(sites) == 4)
            if kind == "rank":
                pivots = [
                    sum(v) - a - b
                    for v in sites
                    for a, b in combinations(v, 2)
                    if b - a == 4
                ]
                check(sorted(pivots) == [4, 6, 22, 24])
            else:
                check(z == (11, 18, 0) and {v[0] for v in sites} == {4, 6})
            check(kind not in seen)
            seen.add(kind)
    check(seen == {"rank", "split"})
    # The same class has at most 61 sites, two classes at most 66.
    check(55 + 19 > max(61, ex.LIMITS[66, 29][1]))


def peak_marks():
    # Each exception has one more expensive piece than the default cap
    # allows. Check the identities of all possible supports.
    primary = list(ex.models(46, 516))
    check(
        {(kind, label) for kind, label, M, t, g in primary if M == 540}
        == {("rank", t) for t in range(66, 70)}
        | {("split", (26, 20)), ("split", (27, 19))}
    )
    check(
        {(kind, label) for kind, label, M, t, g in primary if t <= 241}
        == {("split", (29, 17))}
    )
    for N, x in ((26, 20), (27, 19), (29, 17)):
        check(3 * (x - 3) < 2 * N)
    for t in range(66, 70):
        for z in range(2, 44):
            if abs(3 * z - t) <= 3:
                for e in range(3, 43):
                    if abs(z - e) >= 3:
                        check(0 < abs(z + 2 * e - t) < 46)
    check(
        {(kind, label) for kind, label, M, t, g in ex.models(29, 66)}
        == {("rank", 42), ("split", (18, 11))}
    )
    peak_boxes()


def last_pair():
    # Work in half-units. An unmarked total is a multiple of six.
    check(audit.K(66, 46) == 6 * 265 and audit.path.circle(66) == 34)
    check(audit.K(66, 46) + 27 * 20 + 72 == 6 * 367)
    check(not any(audit.path.full(66, s)) for s in (46, 29))
    check(audit.path.pure(29) // 6 == 126)
    check(ex.bound(66, 46, 29) == 612)
    # Verify the individual piece thresholds and total bills, including
    # the possibility of attaining a large total with several pieces.
    for s, S, h, U, tests in [
        (46, 195, 34, 265, [(528, 528), (534, 534), (540, 540)]),
        (46, 195, 34, 241, [(516, 516), (522, 522)]),
        (29, 66, 28, 125, [(66, 66), (72, 72)]),
        (29, 66, 29, 126, [(84, 84)]),
    ]:
        check(S == ex.LIMITS[66, s][1])
        for M, limit in tests:
            check(ex.cap(s, h, S, M, U) <= limit)
    check(max(M for M, t, g in ex.exceptions(66, 46) if t <= 241) == 522)
    check(max(M for M, t, g in ex.exceptions(66, 46)) == 540)
    check(max(M for M, t, g in ex.exceptions(66, 29) if t < 126) == 72)
    check(max(M for M, t, g in ex.exceptions(66, 29)) == 84)
    peak_marks()
    best = 0
    for v in range(127):
        for p in range(0, 1 + (522 if v == 126 else 540), 6):
            for q in range(0, 1 + (84 if v == 126 else 72), 6):
                marks = 4 if p == 540 or (v == 126 and p == 522) else 6
                marks += 2 if v < 126 and q == 72 else 6
                best = max(best, 2 * (p + q) + 3 * marks)
    check(best == 1242)
    return 8 * best


def verify(demand, charges):
    n, m = 66, 46
    check(demand(n)[1] == 16 * 622)

    # Secondaries up to size 27 only.
    def small(n, a, u):
        return charges(n, a if a <= 27 else 0, u)

    secondary = middle60.secondaries(n, m, small)
    check(secondary == 16 * 63)
    check(charges(n, m, audit.K(n, m))[1] + secondary < demand(n)[1])
    ex.verify(n, m, 28, demand)
    check(n - m - 29 + 27 < 22 and last_pair() < demand(n)[1])
    print("PASS marks at 66,46: 621 < 622")
