"""Stand-alone integer check for fan-labels-dense.md.

Computes fees by intersecting three intervals. The two-path test uses
the full endpoint saving at threshold 4 and a spaced-sum recurrence.
"""

from bisect import bisect_right
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import isqrt


# At each n the entries (A,S,M) start at the indicated m.
# Each is conditional on a path length at most 53 for a single AAA class.
TABLE = {
    72: (54, ((265, 258, 864), (265, 268, 864), (265, 278, 864))),
    73: (52, (
        (253, 236, 864), (265, 246, 864), (265, 258, 864), (265, 268, 864),
        (265, 280, 864), (265, 280, 882), (265, 278, 930),
    )),
    74: (53, (
        (265, 246, 864), (276, 258, 912), (276, 268, 906),
        (266, 280, 894), (266, 291, 894), (266, 290, 930),
    )),
}


def check(condition, *args):
    if not condition:
        raise ArithmeticError(args)


@cache
def layers(x):
    T = Counter(
        i + j + k for i, j, k in combinations(range(1, x - 1), 3)
        if j - i >= 3 and k - j >= 3
    )
    D = Counter(i + j for i, j in combinations(range(1, x - 1), 2) if j - i >= 3)
    return T, D


@cache
def cross(x, y):
    return Counter(i + j for i, j in product(range(1, x - 1), range(1, y - 1)))


@cache
def windows(x, y, z=0):
    row = layers(x)[1] if z == 0 else cross(x, y)
    L = y if z == 0 else z
    out = Counter()
    for i, v in row.items():
        for k in range(1, L - 1):
            out[i + k] += v
    return out


def top(row, count=1):
    if count == 1:
        return max(row.values(), default=0)
    return sum(sorted(row.values(), reverse=True)[:count])


def apart(U, V, a, b):
    """Disjoint formal intervals of lengths a,b. Also used at a=b for gaps."""
    return max(
        (v + w for i, v in U.items() for k, w in V.items() if i - k >= a or k - i >= b),
        default=0,
    )


@cache
def nominal(order):
    residues = Counter(
        (a - c) % 3 for a in range(3, order) for c in range(3, order - a - 2)
    )
    return top(residues) if order >= 12 else 0


def repeat(x):
    return sum(layers(x)[1].values()) if x >= 8 else 0


def separate(x):
    return max(((i - 2) * (x - i - 2) for i in range(4, x - 3)), default=0)


def split(N, x):
    return ((N - 5) * (x - 2) + 1) // 2 if x >= 4 and N >= 8 else 0


@cache
def priced(rows, M):
    """Check prices by intersecting projected intervals, without matching."""
    for j in range(10, (6 * len(rows) + 66 - M + 11) // 12):
        req = (M - 66) // 6 + 2 * j + 1
        if 12 * req <= j * j + 3:
            break
    else:
        return True
    fam = []
    for c in zip(*rows):
        cells = Counter()
        for i, r in enumerate(c):
            cells[r] |= 1 << i
        Z = [cells[k] for k in sorted(cells)]
        cuts = []
        for i in range(len(Z)):
            mask = Z[i]
            for k in range(i + 1, len(Z)):
                mask |= Z[k]
                if mask.bit_count() >= req:
                    cuts.append((k - i + 1, mask))
        fam.append(sorted(cuts))
    A, B, C = sorted(fam, key=len)
    for a, u in A:
        for b, v in B:
            w = u & v
            if w.bit_count() < req:
                continue
            for d, z in C:
                j = max(a + b + d, 10)
                threshold = max(req, (M - 66) // 6 + 2 * j + 1)
                if threshold > w.bit_count():
                    break
                if (z & w).bit_count() >= threshold:
                    return False
    return True


@cache
def path_prices(m, M, length, omit=(), aab_limits=()):
    T = defaultdict(list)
    for i, j, k in combinations(range(1, min(m, length) - 1), 3):
        if j - i >= 3 and k - j >= 3:
            T[i + j + k].append((k, j, i))
    for t, row in T.items():
        if t not in omit:
            check(priced(tuple(row), M), m, "AAA price")
    limits = dict(aab_limits)
    for x in range(8, m - 3):
        y = m - x
        T.clear()
        for i, j in combinations(range(1, x - 1), 2):
            if j - i >= 3:
                for k in range(1, y - 1):
                    T[i + j + k].append((k, j, i))
        for t, row in T.items():
            limit = limits.get((x, y, t), M)
            check(priced(tuple(row), limit), m, x, "AAB price")


@cache
def completions(x, y):
    """Reconstruct partner counts at each pivot from the pair sums."""
    pts = [(a, t) for a, L in enumerate((x, y)) for t in range(L)]
    pairs = Counter((a + b, t + w) for (a, t), (b, w) in combinations(pts, 2))
    used = defaultdict(lambda: [0] * (x + y))
    for v, (a, t) in enumerate(pts):
        excluded = Counter((a + b, t + w) for i, (b, w) in enumerate(pts) if i != v)
        for (b, w), c in (pairs - excluded).items():
            used[a + b, t + w][v] = 2 * c
    return pairs, used


@cache
def lower_order(n, m, u):
    # Any actual order below this threshold fails the summed cross-pair bound.
    for h in range(u, 4 * m):
        marks = (h + 45) // 8
        for t in range(u, min(h, m) + 1):
            if t * (n - t) <= 2 * marks * (n - m) + (n - t) * (n - t - 1) + n - 4 - 2 * (n % 3 == 0):
                return h
    raise ArithmeticError((n, m, u))


def impossible(n, m, x, y, a, i, b, j):
    scale = b - a
    off = i - j
    overlap = -scale * y < off < scale * x and off % scale == 0
    if scale == 1 and overlap:
        return True
    u = x + y
    check(u >= 24, n, m, x, y)
    f = n - 4 - 2 * (n % 3 == 0)
    H = lower_order(n, m, u)
    pairs, used = completions(x, y)
    center = scale * i + a * off
    available = [
        row for (p, t), row in used.items()
        if abs(scale * t + p * off - center) >= H or
        (scale * t + p * off == center and (not overlap or (p - a) % 2 == 0))
    ]
    deficits = [2 * u - n - 1 - sum(col) for col in zip(*available)]
    if n % 2 == 0 and n - u + sum(max(1, z) for z in deficits) > 2 * f:
        return True
    need = sum(max(0, z) for z in deficits)
    if need > 2 * f or m == u:
        return need > 2 * f

    # Two different transformed sums in a common bucket must be separated
    # by at least H. Use a maximum-weight subset with this spacing.
    bins = defaultdict(Counter)
    for (p, t), size in pairs.items():
        if any(p + z == typ and 0 <= total - t < width
               for z, width in enumerate((x, y)) for typ, total in ((a, i), (b, j))):
            continue
        bins[scale * t + p * off][p % 2 if overlap else 0] += size
    values = sorted(bins)
    best = [0]
    for z in values:
        k = bisect_right(values, z - H)
        best.append(max(best[-1], best[k] + max(bins[z].values())))
    extra = max(0, 2 * u - n + 1 - 2 * best[-1])
    return need + 2 * extra * (m - u) > 2 * f


def compare(n, m, S, x, y, a, b, left, right, profile=None):
    if top(left) + top(right) <= S:
        return
    for i, v in left.items():
        for j, w in right.items():
            if min(v, w) < 3 or v + w <= S:
                continue
            if not impossible(n, m, x, y, a, i, b, j):
                check(profile is not None, n, m, "paths", x, y, a, i, b, j)
                profile.paths(x, y, a, i, b, j, v, w)

@cache
def outside(N, x, count):
    best = 0
    for d in range(3):
        for q in range(d, min(N - x + d, (N + d) // 2) + 1):
            best = max(best, q)
            for r in (1, 2):
                p = min(
                    (x - d) // 2,
                    (N + r + 6 - q) // 3,
                    (2 * N + 15 - r + d - 6 * q) // 3,
                )
                if count == 1 and q > d:
                    p = min(p, (x + 6 + r - d) // 3)
                best = max(best, p + q)
    return best


def verify(n, m, single, pair, M, length=53, chord_cap=outside,
           profile=None, omitted=(), omit_sums=(), split_prices=None, aab_limits=(),
           max_split=None, grid=False, aab_cap=None, rank_omissions=(), abc_limit=None,
           nominal_cap=None, min_aaa=0):
    f = n - 4 - 2 * (n % 3 == 0)
    if omit_sums:
        path_prices(m, M, length - 1, aab_limits=aab_limits)
    if profile is None:
        path_prices(m, M, length, omit_sums, aab_limits)
    else:
        profile.path_prices(length, omit_sums)

    def simple(price):
        for v in range(8, price + 1):
            check(6 * v - 12 * (isqrt(12 * v - 4) + 1) + 66 <= M, n, m, price, v)


    def closed(L, H):
        if nominal_cap is not None:
            # Removing a point loses at most floor((H-1)/2) triples.
            if H * (H - 3) // 6 - (H - L) * ((H - 1) // 2) > nominal_cap:
                return False
        return any(
            -9 * a * a + (9 * H + 6 * n - 3) * a - 2 * H * H
            - 3 * (n + 1) * H - n * n - 3 * n + 13 <= 0
            for a in range(L, min(H, m) + 1)
            if (not grid or L < 24 or
                (n - a) * (2 * a - n + 1) <= f + 2 * (n - m) * ((H + 45) // 8))
        )

    def large(V, s, paths):
        check(V <= single, n, m, "one", V)
        if 2 * V <= pair:
            return False
        if s + 2 * paths >= 12:
            check(V + s * (s - 1) // 6 <= pair, n, m, "other step", V, s)
        return True

    for N in range(4, m + 1):
        H = nominal(N) if (n - N) * (2 * N - n) <= 3 * N + f - n else 0
        if H and split_prices is not None:
            # Use actual circle labels when the isoperimetric estimate is loose.
            from polyfan_flex_boxes import domains
            rows = [tuple(cells) for kind, z, cells in domains(N)
                    if kind == "circle" and z[0] == N]
            limit = split_prices.get((N, 0), M)  # Zero path length denotes a circle.
            check(len(rows) == N and all(priced(row, limit) for row in rows),
                  n, m, "circle price", N)
        else:
            simple(H)
        if large(H, m - N, 0):
            extra = separate(min(N + 1, m - N))
            check(not extra or H + extra <= pair, n, m, N, "circle")
        for x in range(4, min(N, m - N) + 1):
            L = N + x
            s, k = m - L, n - L
            same = closed(L, 2 * N)
            if same or N * (N - k - 1) <= 2 * f:
                u = repeat(x)
                cells = tuple((i, j, i + j) for i in range(1, x - 1)
                              for j in range(i + 3, x - 1))
                check(not u or (len(cells) == u and priced(cells, M)), n, m, "repeat", x)
                if same:
                    check(H + u <= pair, n, m, N, x, "circle repeat")
                if large(u, s, 1):
                    extra = max(repeat(s), separate(s), (x - 2) * max(0, min(s, N - x) - 2))
                    check(u + extra <= pair, n, m, N, x, "repeat")
            for y in range(4, min(x, s, N + 1 - x) + 1):
                w = (x - 2) * (y - 2)
                t = s - y
                simple(w)
                if large(w, t, 2):
                    extra = max(H, repeat(x), repeat(t), separate(t), (x - 2) * (t - 2))
                    if w + extra > pair:
                        check(profile is not None, n, m, N, x, y, "separate")
                        check(profile.score(w, extra, M) <= profile.target)
                        check(profile.score(extra, w, M) <= profile.target)
            if N < 8:
                continue
            # Only after a separate exclusion including the closed case.
            if max_split is not None and L > max_split:
                continue
            if (N, x) in omitted:
                check(not same, n, m, "closed split", N, x)
                continue
            tau = min(sum((2 * i + j) % N < x for i in range(N)) for j in (0, 1))
            U = x * (x - 1) // 2
            V = (N * (N - 1 - x) + tau) // 2
            defects = U + V + tau
            allowance = (n - m) * chord_cap(N, x, 1) + s * (N // 2)
            if not same and defects + L * k - k * (k - 1) - f > 3 * allowance:
                continue
            w = split(N, x)
            for parity in (0, 1):
                cells = tuple(
                    (i - a, i, i + a) for i in range(1, x - 1)
                    for a in range(3, N - 2) if (i - a) % 2 == parity
                )
                limit = split_prices.get((N, x), M) if split_prices else M
                check(priced(cells, limit), n, m, "split price", N, x, parity)
            if large(w, s, 1):
                more = repeat(min(s, N + 2 - x))
                if same:
                    more = max(more, top(layers(x)[0]))
                for y in range(4, min(s, N + 1 - x) + 1):
                    if same or y * (N + m - n) + max(0, defects - allowance) <= f:
                        more = max(more, top(windows(x, y)))
                    if x + y <= N:
                        t = x + y
                        r = n - N - t
                        D = (N + t) * (N + t - 1) // 2 - 3 * ((N * t - t + 2) // 2)
                        A = (n - m) * chord_cap(N, t, 2) + (m - N - t) * (N // 2)
                        if closed(N + t, 2 * N) or D + r * (N + t - r + 1) <= 3 * A + f:
                            more = max(more, split(N, y))
                if more and w + more > pair:
                    check(profile is not None, n, m, N, x, "split", w, more)
                    profile.split(N, x, w, more)

    for x in range(12, min(length, m) + 1):
        T = layers(x)[0]
        if rank_omissions:
            check(profile is not None)
            T = Counter({i: v for i, v in T.items() if (x, i) not in rank_omissions})
        if x == length and omit_sums:
            T = Counter({i: v for i, v in T.items() if i not in omit_sums})
        s = m - x
        if large(top(T), s, 1):
            check(s < x and (s < 8 or top(T) + repeat(s) <= pair), n, m, x, "AAA")
            gap = next((h for h in range(x, 3 * x) if closed(x, h)), 3 * x)
            if nominal_cap is not None:
                sums = Counter(sum(row) for row in combinations(range(x), 3))
                while gap < 3 * x and all(
                    sum(sums[i] for i in range(t, 3 * x, gap)) > nominal_cap
                    for t in range(gap)
                ):
                    gap += 1
            eligible = {i: v for i, v in T.items() if v >= min_aaa}
            check(apart(eligible, eligible, gap, gap) <= pair, n, m, x, "AAA AAA")
        for y in range(4, s + 1):
            compare(n, m, pair, x, y, 0, 1, T, windows(x, y), profile)

    for x in range(8, m - 3):
        for y in range(4, m - x + 1):
            s = m - x - y
            U = windows(x, y)
            v = top(U)
            if aab_cap is not None:
                # An independently proved bound on every AAB class.
                # Continue to compare individual sums at their raw sizes.
                v = min(v, aab_cap)
            if not large(v, s, 2):
                continue
            check(max(x, y) > s, n, m, x, y)
            if 12 <= y <= length:
                compare(n, m, pair, x, y, 1, 3, U, layers(y)[0], profile)
            compare(n, m, pair, x, y, 1, 2, U, windows(y, x), profile)
            for h in range(max(x, y), max(U, default=0) - min(U, default=0) + 1):
                if h in (x, y) and s == 0:
                    continue
                if h < x + y - 1 and not closed(x + y, 2 * h) and y * (y - 1 - n + x + y) > 2 * f:
                    continue
                for t, z in U.items():
                    if min(z, U[t + h]) >= 3 and z + U[t + h] > pair:
                        check(profile is not None, n, m, "AAB AAB", x, y, t, h)
                        profile.paths(x, y, 1, t, 1, t + h, z, U[t + h])
            if s >= 4:
                w = max(
                    top(layers(x)[1], y + s - 4), apart(U, windows(x, y, s), x, s),
                    v + max(
                        top(windows(y, s)), top(windows(s, x)), top(windows(s, y)),
                        separate(s), top(layers(s)[0]),
                    ),
                )
                check(w <= pair, n, m, x, y, "AAB", w)

    for x in range(4, m // 3 + 1):
        for y in range(x, (m - x) // 2 + 1):
            for z in range(y, m - x - y + 1):
                s = m - x - y - z
                v = top(cross(x, y), z - 2)
                if abc_limit is not None and v > abc_limit:
                    # Larger ABC pieces must be dealt with separately.
                    simple(abc_limit)
                else:
                    simple(v)
                if not large(v, s, 3):
                    continue
                check(s < z, n, m, x, y, z)
                R = windows(x, y, z)
                # At least two paths share a component. Their disjoint
                # spans have total length at least x+y-2 in step units.
                gap = max(z, x + y - 1) if grid or n in (63, 67, 68) else z
                w = max(min((x - 2) * (y - 2), apart(R, R, gap, gap)), v + top(layers(z)[0]))
                for a, b, c in permutations((x, y, z)):
                    if a >= 8:
                        w = max(w, apart(windows(a, b), windows(a, b, c), a, c))
                    if s >= 4:
                        w = max(w, top(cross(a, b), c + s - 4))
                if s >= 4:
                    w = max(w, v + max(
                        top(windows(z, s)), top(windows(s, z)), top(layers(s)[0]), separate(s)
                    ))
                check(w <= pair, n, m, x, y, z, "ABC", w)


if __name__ == "__main__":
    count = 0
    for n, (first, targets) in TABLE.items():
        for m, row in enumerate(targets, first):
            verify(n, m, *row)
            count += 1
    print("PASS independent dense-class and box audit in", count, "rows")
