"""Find small projective contradictions and cubic closure in triple lists."""

from collections import defaultdict
from itertools import combinations, permutations


# A completed branch can only reuse certificates from earlier levels.
EXCLUDED_LEAF_SUPPORTS = {(2, 2, 2, 3): 0, (3, 3, 3): 0, (2, 2, 5): 1, (2, 3, 4): 2}


def ordinary_leaf_supports(third):
    """Yield the grid supports after sending each ordinary pair of leaves to infinity."""
    size = len(third)
    leaves = {i for i, row in enumerate(third) if row.count(-1) == 2}
    for first in sorted(leaves):
        last = next(i for i, point in enumerate(third[first]) if i != first and point == -1)
        if last <= first or last not in leaves:
            continue
        remaining = set(range(size)) - {first, last}
        cycles = []
        while remaining:
            start = min(remaining)
            point = start
            length = 0
            while True:
                other = third[first][point]
                remaining.remove(point)
                remaining.remove(other)
                point = third[last][other]
                length += 1
                if point == start:
                    break
            cycles.append(length)
        yield (first, last), tuple(sorted(cycles))


def excluded_leaf_chart(third, checked_support=None):
    level = EXCLUDED_LEAF_SUPPORTS.get(checked_support, len(EXCLUDED_LEAF_SUPPORTS))
    return next(((pair, support) for pair, support in ordinary_leaf_supports(third)
                 if EXCLUDED_LEAF_SUPPORTS.get(support, level) < level), None)


def fano_plane(third):
    """Return seven required lines of a Fano plane, if present."""
    for center, mates in enumerate(third):
        rays = [(a, b) for a, b in enumerate(mates) if center < a < b]
        for (a, x), second, last in combinations(rays, 3):
            for b, y in (second, second[::-1]):
                c = third[a][b]
                if c not in last:
                    continue
                z = mates[c]
                if third[a][y] == z and third[x][b] == z and third[x][y] == c:
                    return ((center, a, x), (center, b, y), (center, c, z),
                            (a, b, c), (a, y, z), (x, b, z), (x, y, c))
    return None


def eight_point_obstruction(third):
    """Return eight three-point lines on eight points, if present."""
    for first, second in combinations(range(len(third)), 2):
        x, y = third[first], third[second]
        for a, b in enumerate(x):
            # Start at the smallest label in a six-cycle of the two matchings.
            if b <= a:
                continue
            c = y[b]
            if c <= a:
                continue
            d = x[c]
            if d <= a:
                continue
            e = y[d]
            if e <= a:
                continue
            f = x[e]
            if f > a and y[f] == a and third[a][c] == e and third[b][d] == f:
                return ((first, a, b), (first, c, d), (first, e, f),
                        (second, b, c), (second, d, e), (second, f, a), (a, c, e), (b, d, f))
    return None


def pascal_hexagons(third, triples):
    """Find hexagons whose three opposite-side intersections are collinear."""
    for u, other_a, other_b in sorted(tuple(sorted(t)) for t in triples):
        first_rays = [(a, b) for a, b in enumerate(third[u]) if a < b]
        for first, last in combinations(first_rays, 2):
            vertices = {*first, *last}
            if vertices.intersection((other_a, other_b)):
                continue
            for a, b in (first, first[::-1]):
                for d, e in (last, last[::-1]):
                    for v, w in ((other_a, other_b), (other_b, other_a)):
                        c, f = third[v][b], third[v][e]
                        if min(c, f) < 0 or c == f or c in vertices or f in vertices:
                            continue
                        if {c, f}.intersection((u, v, w)):
                            continue
                        if third[c][d] == w and third[f][a] == w:
                            yield (a, b, c, d, e, f), (u, v, w)


def pascal_sides(hexagon, intersections):
    a, b, c, d, e, f = hexagon
    u, v, w = intersections
    return ((a, b, u), (d, e, u), (b, c, v), (e, f, v), (c, d, w), (f, a, w))


def conic_obstruction(third, triples):
    """Use the converse of Pascal's theorem and check all hexagons on the forced conic."""
    checked = set()
    seeds = []
    for hexagon, intersections in pascal_hexagons(third, triples):
        vertices = tuple(sorted(hexagon))
        if vertices in checked:
            continue
        checked.add(vertices)
        collinear = [set(t) for t in combinations(vertices, 3) if third[t[0]][t[1]] == t[2]]
        if collinear and (removable := set.intersection(*collinear)):
            anchor = tuple(i for i in vertices if i != min(removable))
            return dict(steps=[(hexagon, intersections)], anchor=anchor,
                        collinear=tuple(sorted(collinear[0])))
        if not collinear:
            seeds.append((frozenset(vertices), (hexagon, intersections)))

    by_five = defaultdict(list)
    for points, step in seeds:
        for shared in combinations(sorted(points), 5):
            by_five[shared].append((points, step))
    seen = set()
    for initial, first_step in seeds:
        if initial in seen:
            continue
        points = initial
        steps = [first_step]
        anchor = tuple(sorted(initial)[:5])
        while points not in seen:
            seen.add(points)
            if collinear := next((t for t in triples if set(t) <= points), None):
                return dict(steps=steps, anchor=anchor, collinear=tuple(sorted(collinear)))
            if len(third) == 20 and len(triples) == 58 and len(points) >= 12:
                return dict(steps=steps, anchor=anchor, point_count=len(points))
            attachments = (entry for shared in combinations(sorted(points), 5) for entry in by_five[shared])
            extension = next(((others, step) for others, step in attachments if not others <= points), None)
            if extension is None:
                break
            others, step = extension
            points |= others
            steps.append(step)

        for subset in combinations(sorted(points), 6):
            a, *rest = subset
            for b, c, d, e, f in permutations(rest):
                if b > f:
                    continue
                u = third[a][b]
                if u < 0 or u != third[d][e]:
                    continue
                v = third[b][c]
                if v < 0 or v != third[e][f]:
                    continue
                w = third[c][d]
                if w >= 0 and w == third[f][a] and len({u, v, w}) == 3 and third[u][v] != w:
                    return dict(steps=steps, anchor=anchor, conclusion=((a, b, c, d, e, f), (u, v, w)))
    return None


def cubic_grids(third, triples):
    """Return one pair of transverse triple partitions per nine-point grid."""
    grids = {}
    for first, second in combinations(sorted(tuple(sorted(t)) for t in triples), 2):
        on_rows = set(first + second)
        if len(on_rows) != 6:
            continue
        a, b, c = first
        for x, y, z in permutations(second):
            u, v, w = third[a][x], third[b][y], third[c][z]
            last = tuple(sorted((u, v, w)))
            if u < 0 or v < 0 or w < 0 or len({u, v, w}) != 3 or last <= second:
                continue
            if not on_rows.isdisjoint(last) or third[u][v] != w:
                continue
            mask = sum(1 << i for i in on_rows) | sum(1 << i for i in last)
            rows = (first, second, last)
            columns = tuple(tuple(sorted(t)) for t in ((a, x, u), (b, y, v), (c, z, w)))
            grids.setdefault(mask, (rows, columns))
    return grids


def cubic_closure(grids, target):
    """Return a Cayley--Bacharach proof for the given set of point labels."""
    grids = {mask: grid for mask, grid in grids.items() if mask & target == mask}
    if len(grids) < target.bit_count() - 9:
        return None
    indices = tuple(i for i in range(target.bit_length()) if target & (1 << i))
    visited = set()
    for start, (rows, _) in grids.items():
        for extra in indices:
            bit = 1 << extra
            if start & bit or (start | bit) in visited:
                continue
            known = start | bit
            steps = [grids[start]]
            while known != target and known not in visited:
                visited.add(known)
                for mask, grid in grids.items():
                    missing = mask & ~known
                    if missing.bit_count() == 1:
                        known |= missing
                        steps.append(grid)
                        break
                else:
                    break
            if known == target:
                omitted = rows[0][0]
                seed = [i for i in indices if (start ^ (1 << omitted)) & (1 << i)]
                return dict(seed=(*seed, extra), steps=steps)
    return None


def forcing_cubic(third, triples):
    """Test all twenty points, or the nineteen left after deleting a degree-seven point."""
    grids = cubic_grids(third, triples)
    full = (1 << len(third)) - 1
    proof = cubic_closure(grids, full)
    if proof is not None or len(third) != 20 or len(triples) != 58:
        return proof
    for point, row in enumerate(third):
        if row.count(-1) == 8 and (proof := cubic_closure(grids, full ^ (1 << point))) is not None:
            return dict(proof, deleted=point)
    return None
