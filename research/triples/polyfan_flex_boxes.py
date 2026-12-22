"""Independent small-piece check for the prices in polyfan_flex.md.

Build the actual coordinate sets, then remove any entire extreme row.
This generates every intersection with three integer coordinate intervals.
"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from math import isqrt

MOVES = tuple(permutations((-1, 0, 1)))


def require(ok, *args):
    if not ok:
        raise ValueError(args)


def domains(m, *, pairs=True):
    # Path ranks in their fixed order.
    by_sum = defaultdict(list)
    for a, b, c in combinations(range(1, m - 1), 3):
        if min(b - a, c - b) >= 3:
            by_sum[a + b + c].append((a, b, c))
    for total, cells in by_sum.items():
        yield "rank", total, cells

    # One full circle. Recover the labels in colour order from the
    # actual cyclic triples in each residue class of the sum.
    for n in range(12, m + 1):
        by_sum = defaultdict(list)
        for a, b, c in combinations(range(n), 3):
            gaps = (b - a, c - b, a + n - c)
            if min(gaps) < 3:
                continue
            residue = (a + b + c) % n
            cells = {}
            for i, v in enumerate((a, b, c)):
                d = gaps[i] - gaps[i - 1]
                colour, remainder = divmod(3 * v + d - residue, n)
                require(not remainder, a, b, c, v)
                cells[colour % 3] = d // 3
            by_sum[residue].append(tuple(cells[i] for i in range(3)))
        for residue, cells in by_sum.items():
            yield "circle", (n, residue), cells

    # A path and a full oval. Enlarge the circle while keeping the
    # lifted difference d and the retained path index fixed.
    for length in range(4, m // 2 + 1):
        n = m - length
        for parity in (0, 1):
            cells = []
            for i, d in product(range(1, length - 1), range(3, n - 2)):
                if (i + d) % 2 == parity:
                    first = (parity - i - d) // 2
                    cells.append((i, first, -i - first))
            yield "split", (length, n, parity), cells

    # A pseudoline circle with one repeated path or two distinct paths.
    yield "repeat", m // 2, [(a, b, -a - b) for a, b in combinations(range(1, m // 2 - 1), 2)
                              if b - a >= 3]
    for s in range(4, (m + 1) // 4 + 1):
        t = (m + 1) // 2 - s
        yield "separate", (s, t), [(a, b, -a-b) for a in range(1, s - 1) for b in range(1, t - 1)]

    if not pairs:
        return
    # For a full pair translate min(q) to zero. Whenever D >= -6
    # one has j <= (v+12)/2 < 4n, so the lift is available.
    for n in range(8, m // 2 + 1):
        cap = n * (n - 5) // 2
        max_j = (cap + 12) // 2
        require(max_j < 4 * n)
        # The two other widths sum to at least the q width plus one.
        cells = [(q, q + d, -2 * q - d) for q in range((max_j - 1) // 2) for d in range(3, n - 2)]
        yield "pair", n, cells


def degrees(cells):
    return Counter(sum((a + i, b + j, c + k) in cells for i, j, k in MOVES) for a, b, c in cells)


def interval_scan(m, *, proper=False):
    examined, zeroes = Counter(), set()
    near, best = None, None
    sizes, options = Counter(), set()
    for kind, parameter, points in domains(m):
        if proper and (kind == "pair" or (kind == "circle" and parameter[0] == m)):
            continue
        if kind != "pair":
            sizes[kind] = max(sizes[kind], len(points))
        if len(points) < 19:
            continue
        cells = frozenset(points)
        require(len(points) == len(cells), kind, parameter)
        require(len(set(map(sum, cells))) == 1, kind, parameter)
        todo, seen = [cells], {cells}
        while todo:
            box = todo.pop()
            examined[kind] += 1
            widths = []
            for i, column in enumerate(zip(*box)):
                left, right = min(column), max(column)
                widths.append(right - left + 1)
                for edge in (left, right):
                    if len(box) - column.count(edge) < 19:
                        continue
                    child = frozenset(cell for cell in box if cell[i] != edge)
                    if child not in seen:
                        seen.add(child)
                        todo.append(child)
            v = len(box)
            if kind == "pair":
                v = min(v, parameter * (parameter - 5) // 2)
            j = sum(widths)
            fee = 6 * (v - 2 * j + 11)
            best = max(best, fee) if best is not None else fee
            if v >= 26:
                trial = 6 * (v - 2 * max(19, j) + 11)
                near = max(near, trial) if near is not None else trial
            if fee < -6 or fee == -6 and j < 19:
                continue
            require(kind != "pair", m, parameter, fee)
            if any(len(set(col)) != w for col, w in zip(zip(*box), widths)):
                continue
            deg = degrees(box)
            if sum(k * c for k, c in deg.items()) == 6 * v - 2*j:
                if fee == 0:
                    zeroes.add((kind, v, j, tuple(sorted(widths)), deg[5]))
                if fee > 0 or deg[5]:
                    options.add((v, j, fee, min(6, deg[5])))
            # A strict subset or extra chain can only lower the signed
            # amount. In this case allow the whole curve's six marks.
            for chains in range(j, (v + 12) // 2 + 1):
                for size in range(max(19, 2 * chains - 12), v + 1):
                    if chains == j and size == v:
                        continue
                    charge = 6 * (size - 2 * chains + 11)
                    if charge == -6 and chains <= 18:
                        continue
                    options.add((size, j, charge, 6))
    return examined, zeroes, near, best, options, sizes


def expansion(v):
    return v + isqrt(12 * v - 4) + 1 + 3


def whole_curve(m, options, cap):
    # A single small curve can have at most two contributing pieces.
    if not options:
        return (0,) * 4
    small = min(v for v, _, _, _ in options)
    triples = m * (m - 1) // 6
    require(3 * small > cap and expansion(2 * small) + expansion(small) > triples
            and 3 * expansion(small) > triples, m, cap, small)
    pairs = []
    for left, right in combinations_with_replacement(options, 2):
        v, j, c, s = left
        w, k, d, t = right
        if v + w <= cap or v + w + j + k + 6 <= triples:
            pairs.append((c + d, min(s + t, 6)))
    items = [(c, s) for _, _, c, s in options] + pairs
    return tuple(max([0] + [20 * c + amount * s for c, s in items]) for amount in (20, 24, 25, 30))


def verify():
    total = 0
    zero_shapes = {
        (kind, 19, 15, (5, 5, 5), 0) for kind in ("rank", "split", "circle")
    }
    more = {(kind, v, j, w, k) for kind in ("rank", "split", "circle")
            for v, j, w, k in (
                (21, 16, (5, 5, 6), 0), (23, 17, (5, 6, 6), 1), (25, 18, (6, 6, 6), 2))}
    more.add(("circle", 27, 19, (6, 6, 7), 3))
    for m, signed, base, extra in (
        (20, -12, 0, 0), (21, 0, 0, 0), (22, 0, 0, 3),
        (23, 6, 6, 4), (24, 18, 18, 3), (25, 24, 24, 6),
    ):
        examined, zeroes, near, best, options, sizes = interval_scan(m)
        total += sum(examined.values())
        require(best == signed, m, best)
        if m <= 21:
            require(near <= -12 and zeroes == (zero_shapes if m == 21 else set()), m, near, zeroes)
        if m == 22:
            require(zeroes == zero_shapes | more, m, zeroes)
        limits = whole_curve(m, options, max(sizes.values()))
        require(limits == tuple(20 * base + a * extra for a in (20, 24, 25, 30)), m, limits)
        print("PASS size", m, "boxes", sum(examined.values()), "twentieths per curve", limits)
    print("PASS total boxes", total)


if __name__ == "__main__":
    verify()
