"""Three large classes on 52 originals. See twopath65.md."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement

import audit72 as audit
import fan_labels_dense_audit as dense
import twopath65
from audit_120 import check


def parts(room, largest):
    yield ()
    for a in range(min(room, largest), 3, -1):
        for tail in parts(room - a, a):
            yield (a,) + tail


@cache
def counts(x, y=0, z=0, minimum=60):
    if y == 0:
        row = dense.layers(x)[0]
    else:
        row = dense.windows(x, y, z)
    return tuple((t, v) for t, v in row.items() if v >= minimum)


def paths(P, minimum=60, interior=27):
    for labels in combinations_with_replacement(range(len(P)), 3):
        a, b, c = labels
        if a == c:
            row = counts(P[a], minimum=minimum)
        elif a == b:
            row = counts(P[a], P[c], minimum=minimum)
        elif b == c:
            row = counts(P[c], P[a], minimum=minimum)
        else:
            row = counts(P[a], P[b], P[c], minimum)
        if row:
            check(sum(P[i] - 2 for i in set(labels)) >= interior)
            for t, v in row:
                yield labels, t, v


def compatible(P, left, right, n=65, m=52):
    A, i, _ = left
    B, j, _ = right
    if A == B:
        gap = max(P[a] for a in A)
        if A[0] == A[2]:
            gap = dense.lower_order(n, m, gap)
        return abs(i - j) >= gap
    X, Y = Counter(A) - Counter(B), Counter(B) - Counter(A)
    if sum(X.values()) > 1:
        return True
    return i - j >= P[next(iter(X))] or j - i >= P[next(iter(Y))]


def path_triples(n=65, m=52, minimum=60, interior=27, pair=173, total=0):
    # Include precisely the participating paths, omitting all other positions.
    # Ties between upper bounds are resolved by the generator order.
    for P in parts(m, m):
        classes = sorted(paths(P, minimum, interior), key=lambda row: -row[2])
        if len(classes) < 3 or classes[0][2] + classes[1][2] < pair:
            continue
        for a, first in enumerate(classes):
            if 2 * first[2] < pair:
                break
            for b in range(a + 1, len(classes)):
                second = classes[b]
                if first[2] + second[2] < pair:
                    break
                if not compatible(P, first, second, n, m):
                    continue
                for last in classes[b + 1:]:
                    if first[2] + second[2] + last[2] < total:
                        break
                    if len(set(first[0] + second[0] + last[0])) < len(P):
                        continue
                    if compatible(P, first, last, n, m) and compatible(P, second, last, n, m):
                        yield P, first, second, last


def circles():
    for N in range(4, 53):
        # If the circle is the oval, no large path-only class fits
        # on the remaining component. All three classes must be splits.
        check(min(N - 1, 52 - N) < 27)
        if N >= 8:
            for x in range(4, min(N, 52 - N) + 1):
                check(dense.split(N, x) < 60 or N + x - 2 >= 27)
            for x, y, z in combinations_with_replacement(range(4, N + 1), 3):
                if x + y + z <= 52 - N and dense.split(N, x) >= 60:
                    check(dense.split(N, y) + dense.split(N, z) < 173)
        # If the circle is the pseudoline, only PPP, repeat and
        # separate can occur. Other paths lie on the oval.
        lone = dense.nominal(N) if N <= audit.path.circle(65) else 0
        check(lone < 60 or N >= 27)
        for P in parts(52 - N, N):
            if sum(x - 1 for x in P) >= N:
                continue
            offers = [((), lone)]
            for i, x in enumerate(P):
                offers.append(((i,), dense.repeat(x)))
                for j in range(i):
                    offers.append(((j, i), (x - 2) * (P[j] - 2)))
            large = [(A, v) for A, v in offers if v >= 60]
            for A, _ in large:
                check(N + sum(P[i] - 2 for i in A) >= 27)
            for rows in combinations(large, 3):
                if sum(sorted(v for _, v in rows)[1:]) < 173:
                    continue
                # A lone circle plus a repeat forces a closed 2N-grid.
                check(any(not A for A, _ in rows))
                check(any(
                    len(A) == 1 and dense.lower_order(65, 52, N + P[A[0]]) > 2 * N
                    for A, _ in rows
                ), N, P, rows)


def verify():
    circles()
    count = 0
    for P, a, b, c in path_triples():
        check(len(P) == 2)
        sums = {sum(A): t for A, t, _ in (a, b, c)}
        check(set(sums) == {0, 1, 2})
        x, y = P
        for row in twopath65.survivors(65, 52, x, y, sums[1], (0, sums[0])):
            check((2, sums[2]) not in row[3], P, sums, row)
        count += 1
    check(count == 1012)
    print("PASS three large classes", count, "path candidates and all circles")


def cost(profile, one, pair):
    """Two largest classes plus an unrestricted tail with sizes <= 59."""
    check((profile.n, profile.m, one, pair) == (65, 52, 198, 192))
    value = profile.best(one, profile.budget, True)
    for v in range(24, one + 1):
        for w in range(24, min(v, pair - v) + 1):
            room = profile.budget - v - w - profile.j[v] - profile.j[w] - 6
            if room < 0:
                break
            top = 6 * (v + w) - profile.fee(v, profile.limit) - profile.fee(w, profile.limit)
            value = max(value, top + profile.best(min(59, w), room, False))
    return value


if __name__ == "__main__":
    verify()
