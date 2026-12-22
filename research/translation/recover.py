"""Recover one permutation from an unlabelled triple table and audit it.

Python 3, standard library. Inputs in this experiment have no high lines.
A failed sufficient test is inconclusive. The labels in the fixture are
used only to generate the input and to check the recovered answer.
"""

from collections import Counter
from itertools import combinations
from random import Random

from witnesses import CASES, blocks


def triple_table(n, triples):
    table = [[-1] * n for _ in range(n)]
    for a, b, c in triples:
        assert len({a, b, c}) == 3 and 0 <= min(a, b, c) and max(a, b, c) < n
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            assert table[x][y] == -1
            table[x][y] = table[y][x] = z
    return table


def partial_majority(table, a, b):
    """One ordered seed pair, no search. Missing products cast no vote."""
    n = len(table)
    inverse = []
    for x, ax in enumerate(table[a]):
        if ax >= 0 and (y := table[b][ax]) >= 0:
            inverse.append((x, y))
    result = {}
    support = []
    for z, row in enumerate(table):
        votes = Counter(table[y][row[x]] for x, y in inverse if row[x] >= 0)
        votes.pop(-1, None)
        target, count = votes.most_common(1)[0] if votes else (None, 0)
        support.append(count)
        if 2 * count > n:
            result[z] = target
    # Any two strict majorities share a voter. Its partial map is injective.
    assert len(set(result.values())) == len(result)
    assert a not in result or result[a] == b
    return result, support


def recover(table, a, b):
    """Require a full permutation, retaining the original all-or-nothing API."""
    result, support = partial_majority(table, a, b)
    if len(result) < len(table):
        return None, next(c for c in support if 2 * c <= len(table))
    return [result[z] for z in range(len(table))], min(support)


def audit(table, perm):
    n = len(table)
    assert sorted(perm) == list(range(n))
    inv = [0] * n
    for i, j in enumerate(perm):
        inv[j] = i
    # r[i][a] = T^(-i)(a), c[j][p] = T^(j-1)(p)
    r, c = [list(range(n))], [inv]
    for _ in range(9):
        r.append([inv[x] for x in r[-1]])
    for _ in range(3):
        c.append([perm[x] for x in c[-1]])
    starts = {(i, j) for i in range(9) for j in range(3)}
    cells = starts | {(i+1, j+1) for i, j in starts}
    assert (len(starts), len(cells)) == (27, 38)
    skipped = {a for a in range(n) if len({v[a] for v in r}) < 10}
    bad = [bytearray([int(a in skipped)]) * n for a in range(n)]
    holes = errors = 0
    for a, row in enumerate(table):
        for p, t in enumerate(row):
            if t < 0:
                holes += 1
                affected = cells
            else:
                other = table[perm[a]][inv[p]]
                if other < 0 or t == other:
                    continue
                errors += 1
                affected = starts
            for i, j in affected:
                bad[r[i][a]][c[j][p]] = 1
    exact = sum(sum(row) for row in bad)
    bill = n * len(skipped) + 38 * holes + 27 * errors
    assert exact <= bill
    # Independent cross-check of a complete row by reading the 27 equalities.
    a = 0
    for p in range(n):
        x, valid = a, a not in skipped
        for _ in range(9):
            y = perm[p]
            for _ in range(3):
                valid = valid and table[x][y] == table[perm[x]][inv[y]] != -1
                y = inv[y]
            x = perm[x]
        assert valid == (bad[a][p] == 0)
    return (holes - n) // 2, len(skipped), errors, exact, bill


def cyclic(n):
    for x, y in combinations(range(n), 2):
        z = (-x-y) % n
        if y < z:
            yield x, y, z


def run(name, k, m, triples, short=False):
    n = k * m
    labels = list(range(n))
    Random(859).shuffle(labels)
    table = triple_table(n, (tuple(labels[x] for x in triple) for triple in triples))
    # Seed by the first two positions AFTER shuffling. No retries.
    perm, votes = recover(table, 0, 1)
    assert perm is not None
    a, b = labels.index(0), labels.index(1)

    def expected(x):
        if short:
            return sum(i * ((x//i + b//i - a//i) % 3) for i in (1, 3, 9, 27, 81, 243))
        return k * ((x//k + b//k - a//k) % m) + (x + b - a) % k

    assert all(perm[labels[x]] == labels[expected(x)] for x in range(n))
    d, s, e, exact, bill = audit(table, perm)
    j = min((n - 9) // 5, n - 69)
    limit = j * (2 * (n-j) - 9)
    assert (exact < limit) != short
    if not short:
        off_law = sum(1 for tr in triples if sum(x % k for x in tr) % k or
                      sum(x // k for x in tr) % m)
        assert exact <= n * s + 38 * (n + 2*d + 6*off_law)
    else:
        off_law = 0
        assert d == n-6 and s == n and e == 0 and exact == n*n
        price = 90*d - 288
        assert 1277*price >= 128*n*(n-1) + 2122*d
        assert 6*(n*(n-1) - 2*d) > 5*n*(n-1)
    print(f"{name:12} {n:4} {votes:5} {d:4} {s:4} {e:4} {exact:7} {bill:7} {limit:7} {off_law:>5}")


def elementary_threes():
    # F_3^6, with all but two lines removed from one parallel class.
    digits = (1, 3, 9, 27, 81, 243)
    for a, b in combinations(range(729), 2):
        c = sum(i * ((-(a//i) - (b//i)) % 3) for i in digits)
        if b < c and not (a // 3 == b // 3 and a >= 6):
            yield a, b, c


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions for this audit")
    print("fixture         n votes    D skip  err   exact    bill   limit wrong")
    run("cyclic", 500, 1, list(cyclic(500)))
    for k, m in CASES:
        run("patched", k, m, list(blocks(k, m)))
    run("short", 3, 243, list(elementary_threes()), short=True)
