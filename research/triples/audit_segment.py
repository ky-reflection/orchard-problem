"""Independent rank-index audit of orchard_segment.lean and segment.md."""

from collections import Counter
from functools import cache
from itertools import combinations, product

from audit_path_bounds import ROWS, check


@cache
def triples(s):
    # Count directly, including every formal sum, with no geometric input.
    return Counter(map(sum, combinations(range(s), 3)))


def transitions():
    # Floor increments are nonnegative. The only test involving
    # their fractional parts is whether a zero increment is allowed.
    # Larger increments already give a fall of at least four.
    b = {"N": 1, "X": -1, "Y": 1, "Z": 0}
    matrix = []
    for a in b:
        for d in b:
            if d == "N" and a != "N":
                continue
            falls = []
            for i, j in product(range(4), repeat=2):
                x = int(d in "NX") - int(a in "NX")
                z = int(d == "Z") - int(a == "Z")
                if i == 0 and x <= 0 or j == 0 and z <= 0:
                    continue
                fall = 2 * (i + j + (i if a != "N" else 0)) + b[a] - b[d]
                check(fall >= 3)
                if fall < 4:
                    check({(i, x), (j, z)} == {(0, 1), (1, -1)})
                falls.append(fall)
            matrix.append(min(falls))
    check(matrix == [4, 6, 4, 3, 6, 4, 3, 4, 6, 5, 3, 5, 6])
    return len(matrix)


def verify(n, m, s, stats, combined=None):
    L = 3 * (s - 1)
    k = n - m
    ell = n - s
    f = n - 4 - 2 * (n % 3 == 0)
    check(m >= s >= 37 and k >= 1)
    counts = triples(s)

    def needed(pure):
        missing = s * (s - 1) // 2 - 3 * pure
        # First integer satisfying both pair budgets.
        return max(
            missing - f + (ell + 1) // 2 * (n % 2 == 0),
            (missing + ell * (s - ell + 1) - f + 2) // 3,
        )

    check(needed(0) > ell * (s // 2))
    lower = []
    for u in range(s, m + 1):
        cross = u * (n - u) - (n - u) * (n - u - 1) - f
        sites = next(q for q in range(s, 4 * n) if 2 * k * ((q + 45) // 8) >= cross)
        lower.append(sites)
    check(min(lower) == lower[-1] and 2 * min(lower) >= L)
    # Enumerate residues using both orientations. The second sum
    # is counted directly at its own indices rather than reflected.
    for q in range(min(lower), L + 1):
        for t in range(L - q + 1):
            stats["double"] += 1
            gap = (
                needed(sum(counts[i] for i in range(t % q, L + 1, q)))
                - (m - s) * (s // 2)
                - k * ((q + 45) // 8)
            )
            if gap <= 0 and m > s:
                # A smooth spare must supply a distinct unoccupied residue.
                roots = Counter((t-i-j) % q for i, j in combinations(range(s), 2))
                sizes = sorted((v for z, v in roots.items() if z >= s), reverse=True)
                gap += (m-s) * (s//2) - sum(sizes[:m-s])
            check(gap > 0, n, m, s, t, q, gap)
            stats["double gap"] = min(stats.get("double gap", gap), gap)

    for t in range(L + 1):
        stats["single"] += 1
        need = needed(counts[t])
        if need > ell * (s // 2):
            continue
        C, D = sorted((t - s + 1, 2 * s - 2 - t))
        check(0 < C <= D)
        # Direct integer form of the three disjunctive inequalities.
        cap = max(
            x
            for x in range(s // 2 + 1)
            if 5 * x <= 2 * D + 1 or 5 * x <= s + 18 or 4 * x <= s + 9
        )
        smooth = (D + 1) // 2
        check(
            2 * sum(1 for i in range(s) if 0 <= t - 2 * i < s and i != t - 2 * i)
            <= s + 1
        )
        gap = need - k * cap - (m - s) * smooth - (s + 1) // 2
        if gap <= 0 and combined is not None:
            gap += k * cap - combined(C, D, k)
            stats["layer tests"] += 1
        check(gap > 0, n, m, t, gap)
        stats["single gap"] = min(stats.get("single gap", gap), gap)
        stats["active"] += 1
    stats["rows"] += 1


def audit():
    stats = Counter()
    for n, (lo, length, values) in ROWS.items():
        for m in range(lo, lo + len(values)):
            verify(n, m, length + 1, stats)
    print("PASS independent segments", dict(stats), "transition types", transitions())


if __name__ == "__main__":
    audit()
