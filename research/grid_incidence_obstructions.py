"""Find small projective contradictions and cubic closure in triple lists."""

from collections import Counter, defaultdict
from itertools import combinations, permutations

from grid_same_neighbor import certified_twenty_chart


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
    for pair, support in ordinary_leaf_supports(third):
        if EXCLUDED_LEAF_SUPPORTS.get(support, level) < level:
            return pair, support
        # These three branches were closed without borrowing from support 9.
        if checked_support == (9,) and support in {(2, 7), (3, 6), (4, 5)}:
            return pair, support
    return None


def same_neighbor_chart_cycles(third):
    if len(third) != 20:
        return
    neighbors = [{p for p, mate in enumerate(row) if p != point and mate == -1}
                 for point, row in enumerate(third)]
    degrees = list(map(len, neighbors))
    if sum(degrees) != 32:
        return
    by_neighbor = defaultdict(list)
    for leaf, degree in enumerate(degrees):
        if degree == 1:
            neighbor, = neighbors[leaf]
            by_neighbor[neighbor].append(leaf)
    for neighbor, leaves in by_neighbor.items():
        for first, second in combinations(leaves, 2):
            last = third[first][second]
            if last < 0 or not certified_twenty_chart(neighbors, neighbor, first, second, last):
                continue
            remaining = set(range(20)) - {first, second, last, neighbor}
            cycles = []
            while remaining:
                start = point = min(remaining)
                cycle = []
                while True:
                    mate = third[first][point]
                    successor = third[second][mate]
                    cycle.extend((tuple(sorted((first, point, mate))), tuple(sorted((second, mate, successor)))))
                    remaining.remove(point)
                    remaining.remove(mate)
                    point = successor
                    if point == start:
                        break
                cycles.append(cycle)
            cycles.sort(key=len)
            yield degrees[last], tuple(sorted((first, second, last))), cycles


def excluded_same_neighbor_charts(third):
    """Find fixed triples forcing a closed 20-point support with a common singleton."""
    for last_degree, infinity, cycles in same_neighbor_chart_cycles(third):
        widths = tuple(len(cycle) // 2 for cycle in cycles)
        if widths == (2, 2, 2, 2):
            selected = cycles[:3]
        elif widths == (2, 2, 4) and last_degree == 3:
            # After two fixed 2-cycles, either completion is excluded at degree three.
            selected = cycles[:2]
        elif widths == (2, 3, 3):
            selected = cycles[:2]
        elif widths == (4, 4) and last_degree == 3:
            selected = cycles
        else:
            continue
        yield (infinity, *(triple for cycle in selected for triple in cycle))


def excluded_three_cycles(third, complete_degrees):
    """Use the closed 3+5 and 2+3+3 supports at the verified degrees."""
    for last_degree, infinity, cycles in same_neighbor_chart_cycles(third):
        if last_degree in complete_degrees and tuple(len(cycle) // 2 for cycle in cycles) in ((3, 5), (2, 3, 3)):
            yield infinity, *next(cycle for cycle in cycles if len(cycle) == 6)


def excluded_degree_three_cycles(third):
    yield from excluded_three_cycles(third, (3,))


def excluded_four_cycles(third):
    """Use the closed 4+4 and 2+2+4 supports at either singleton degree."""
    for _, infinity, cycles in same_neighbor_chart_cycles(third):
        if tuple(len(cycle) // 2 for cycle in cycles) in ((4, 4), (2, 2, 4)):
            yield infinity, *next(cycle for cycle in cycles if len(cycle) == 8)


def excluded_two_disjoint_cycles(third):
    """Two 2-cycles leave four rows, whose partitions are 4 and 2+2."""
    for _, infinity, cycles in same_neighbor_chart_cycles(third):
        if len(cycles) >= 3 and len(cycles[0]) == len(cycles[1]) == 4:
            yield infinity, *cycles[0], *cycles[1]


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
            if len(third) == 20 and len(triples) == 58 and len(points) >= 11:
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


def cubic_closure(grids, target, minimum=None, *, reject_eighteen=None):
    """Find the target closure or an earlier contradiction on eighteen labels."""
    if minimum is None:
        minimum = target.bit_count()
    grids = {mask: grid for mask, grid in grids.items() if mask & target == mask}
    first_count = minimum if reject_eighteen is None else min(minimum, 18)
    if len(grids) < first_count - 9:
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
            while known not in visited:
                size = known.bit_count()
                obstruction = reject_eighteen(known) if size == 18 and reject_eighteen is not None else None
                if size >= minimum or obstruction is not None:
                    omitted = rows[0][0]
                    seed = [i for i in indices if (start ^ (1 << omitted)) & (1 << i)]
                    proof = dict(seed=(*seed, extra), steps=steps)
                    remaining = target ^ known
                    if remaining.bit_count() == 1:
                        proof["deleted"] = remaining.bit_length() - 1
                    if obstruction is not None:
                        proof.update(obstruction)
                    return proof
                visited.add(known)
                for mask, grid in grids.items():
                    missing = mask & ~known
                    if missing.bit_count() == 1:
                        known |= missing
                        steps.append(grid)
                        break
                else:
                    break
    return None


def cyclic_nineteen_labelings(third, points, triples):
    """Label the 43-line subset as the order-19 coset with label 1 deleted."""
    triple_degrees = Counter(point for triple in triples for point in triple)
    leaves = sorted(point for point in points if triple_degrees[point] == 8)
    if len(leaves) != 3:
        return

    # Starting from 0, 9 and 17, each pair forces its third label -a-b.
    forcing_pairs = ((0, 9), (0, 17), (9, 17), (0, 12), (9, 2), (17, 10), (17, 7),
                     (9, 7), (10, 12), (0, 14), (10, 3), (0, 6), (17, 3), (2, 13), (0, 4))
    for assignment in permutations(leaves):
        representatives = dict(zip((0, 9, 17), assignment))
        used = set(assignment)
        for a, b in forcing_pairs:
            point = third[representatives[a]][representatives[b]]
            if point not in points or point in used:
                break
            representatives[(-a - b) % 19] = point
            used.add(point)
        else:
            labels = {point: label for label, point in representatives.items()}
            if all(sum(labels[point] for point in triple) % 19 == 0 for triple in triples):
                yield labels


def cyclic_nineteen_extension(third, points, labels):
    """Check the chord and polar-conic conditions at both exterior points."""
    first, second = sorted(set(range(len(third))) - points)
    if third[first][second] not in points:
        return False
    for exterior in (first, second):
        sources = []
        chords = 0
        for point in points:
            partner = third[exterior][point]
            if partner <= point or partner not in points:
                continue
            a, b = labels[point], labels[partner]
            completion = (-a - b) % 19
            if completion == 1:
                chords += 1
            elif completion in (a, b):
                sources.append(completion)
            else:
                return False
        if chords != 1 or len(sources) != 6 or sum(sources) % 19:
            return False
    return True


def eighteen_cubic_obstruction(third, triples, mask):
    """Find a contradiction on eighteen forced cubic points in a complete triple list."""
    points = frozenset(i for i in range(len(third)) if mask & (1 << i))
    internal = tuple(t for t in triples if all(point in points for point in t))
    count = len(internal)
    if count == 42 or count >= 44:
        return dict(points=sorted(points), internal_count=count)
    if count != 43:
        return None

    labelings = tuple(cyclic_nineteen_labelings(third, points, internal))
    if not labelings:
        return dict(points=sorted(points), internal_count=count, premises=internal)
    if any(cyclic_nineteen_extension(third, points, labels) for labels in labelings):
        return None
    return dict(points=sorted(points), internal_count=count, premises=triples)


def forcing_cubic(third, triples, *, no_four=False):
    """Find a cubic contradiction, using exact interior counts when no four are collinear."""
    grids = cubic_grids(third, triples)
    count = len(third)
    target = (1 << count) - 1
    if count != 20 or len(triples) != 58:
        return cubic_closure(grids, target)
    if not no_four:
        return cubic_closure(grids, target, 19)

    triples = tuple(sorted(tuple(sorted(t)) for t in triples))

    def reject_eighteen(mask):
        return eighteen_cubic_obstruction(third, triples, mask)

    return cubic_closure(grids, target, 19, reject_eighteen=reject_eighteen)
