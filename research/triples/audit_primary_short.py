"""Independent integer caps for the ten class rows of threshold-75.md.

The geometric reduction, class-size bounds, cut losses and the selected
label allocations are inputs. See docs/formalization/FINITE.md for the
proof. By default only Python's standard library is used.
"""

import argparse
import csv
from itertools import combinations
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
KINDS = ("rank", "circle", "split", "repeat", "separate")

# Equality in the relaxed class problem only. These lists need not be
# realisable in an arrangement or as tight label allocations.
TIGHT = {
    (75, 59): (287, 27, 24),
    (75, 60): (288, 42),
    (76, 57): (288,),
    (76, 58): (288,),
    (76, 59): (287, 27, 27),
    (77, 59): (300,),
    (77, 60): (300, 30, 24),
    (77, 61): (299, 43),
    (79, 62): (313, 43, 24),
    (79, 63): (319, 48, 24),
}


def check(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


def rows(name):
    with (HERE / name).open(encoding="ascii", newline="") as stream:
        yield from csv.DictReader(stream)


def labels():
    table = {}
    for z in rows("fan_labels_costs0.csv"):
        key = int(z["m"]), z["kind"]
        check(key not in table and z["tau"] == "0", key)
        table[key] = {p: int(z[str(p)]) for p in (23, 28)}
    return table


def envelope(n, m, A, table):
    """One price for the five label models, in addition to the square bound."""
    p = 23 if m == 57 else 28
    e = max(table[min(m, (n + 3) // 2) if t == "circle" else m, t][p] for t in KINDS)
    check(e >= 0, n, m, p, e)
    r = {
        v: max(1 + isqrt(12 * v - 4), (6 * v - e + p - 1) // p) for v in range(8, A + 1)
    }
    # Units of 96. Extend to the unreachable positive residuals 1..7.
    fee = [0] + [A] * 7 + [2 * r[v] - 11 for v in r]
    for v, j in r.items():
        check(j >= 10 and 0 <= fee[v] <= A, v, j)
        for s in range(A - v + 1):
            check(fee[s + v] <= fee[s] + fee[v], n, m, s, v)
    return p, e, {v: (v + j + 3, v - fee[v]) for v, j in r.items()}


def prove(items, S, b, room, cap, depth=0):
    """A node certifies total gain <= cap. At most two maxima are removed."""
    check(cap >= 0 and room >= 0, depth, b, room, cap)
    live = [
        (v, weight, gain)
        for v, (weight, gain) in items.items()
        if v <= b and weight <= room and gain > 0
    ]
    if all(room * gain < (cap + 1) * weight for _, weight, gain in live):
        return 0
    check(depth < 2, depth, b, room, cap)
    # In any remaining nonempty list, take a class of maximum size v.
    # Every other size is <= v and each pair sums to at most S.
    return 1 + sum(
        prove(items, S, min(v, max(0, S - v)), room - weight, cap - gain, depth + 1)
        for v, weight, gain in live
    )


def book(items, A, S, U, cap):
    """Optional direct check of the unordered steps in OrchardPath.Book.Correct."""
    import numpy as np

    # For weight >= 1 and gain <= A all stored maxima are <= A * U.
    check(0 <= A <= 319 and 0 <= U <= 505, A, U)
    best = np.zeros((A + 1, U + 1), dtype=np.int64)
    for v, (weight, gain) in items.items():
        check(1 <= weight and -A <= gain <= A, v, weight, gain)
        best[v] = best[v - 1]
        nxt = min(v, max(0, S - v))
        # Increasing room allows repeated copies when nxt == v.
        for room in range(weight, U + 1):
            best[v, room] = max(best[v, room], gain + best[nxt, room - weight])

    check(np.all(best >= 0) and best[A, U] == cap, best[A, U], cap)
    check(np.all(best[:, 1:] >= best[:, :-1]), "budget monotonicity")
    steps = 0
    for v, (weight, gain) in items.items():
        if weight > U:
            continue
        # The arbitrary first class need not be largest. Extra labels only
        # increase its weight, so monotonicity covers those steps too.
        nxt = np.minimum(np.arange(v, A + 1), max(0, S - v))
        check(np.all(best[v:, weight:] >= gain + best[nxt, : U - weight + 1]), v)
        steps += (U - weight + 1) * (A - v + 1)
    return best.size, steps


def audit(full_book=False):
    table = labels()
    seen = set()
    nodes = states = steps = 0
    for row in rows("path_middle.csv"):
        if not int(row["length"]):
            continue
        n, m, k, w, A, S, main = (
            int(row[t]) for t in ("n", "m", "k", "w", "A", "S", "primary")
        )
        key = n, m
        check(key in TIGHT and key not in seen and m + k == n, key)
        seen.add(key)
        f = n - 4 - 2 * (n % 3 == 0)
        check(m % 2 or (m // 2 - k) * (k - 1) > f, key, "full pair")
        U = min(m * (m - 3) + 6, n * (n - 1) + f - 3 * m * k - w) // 6
        check(8 <= A <= 319 and 0 <= U <= 505 and main % 96 == 0, key)
        p, e, items = envelope(n, m, A, table)
        cap = main // 96
        nodes += prove(items, S, A, U, cap)
        xs = TIGHT[key]
        check(all(x + y <= S for x, y in combinations(xs, 2)), key, xs)
        check(sum(items[x][0] for x in xs) <= U, key, xs)
        check(sum(items[x][1] for x in xs) == cap, key, xs)
        if full_book:
            count, tests = book(items, A, S, U, cap)
            states += count
            steps += tests
        print(n, m, "knot", p, e, "budget", U, "primary", main, "tight sizes", xs)
    check(seen == set(TIGHT), seen)
    print("PASS reduced class caps", len(seen), "rows,", nodes, "split nodes")
    if full_book:
        print("PASS all budgets and first classes", states, "states,", steps, "steps")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--full-book", action="store_true", help="also check all steps with NumPy"
    )
    audit(cli.parse_args().full_book)
