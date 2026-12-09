"""Exact projective extensions of the classical (16,37) and (19,52) orchards."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations
import json
from math import comb, isqrt

from sympy import CRootOf, QQ, sqrt, symbols


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def normalize(vector):
    scale = next((coordinate for coordinate in vector if coordinate), None)
    if scale is None:
        raise ValueError("zero projective vector")
    return tuple(coordinate / scale for coordinate in vector)


def lines(points):
    incidences = defaultdict(set)
    for (i, p), (j, q) in combinations(enumerate(points), 2):
        incidences[normalize(cross(p, q))].update((i, j))
    return incidences


def kuhne_sixteen():
    # Kuehne, Szemberg and Tutaj-Gasinska, Theorem B(v). The rows of their
    # matrix are used as projective points, by duality.
    t = (3 + sqrt(5)) / 4
    field = QQ.algebraic_field(sqrt(5))
    points = [
        (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, 1, 2), (0, 1, 1),
        (1, 3 - 2*t, 2), (1, 2*t - 2, 4*t - 4), (1, 3*t - 2*t*t, 2*t - 1),
        (1, 3*t - 2*t*t, t), (1, 2*t - 2, 2*t - 1), (1, 3 - 2*t, 4*t - 4),
        (1, 1 + 2*t - 2*t*t, 1), (1, 0, 2*t - 2), (1, 1 - 2*t, 0),
        (1, 1 + 2*t - 2*t*t, t),
    ]
    return field, [normalize(tuple(map(field.convert, point))) for point in points]


def bgs_nineteen():
    # A symmetric realization of the incidence list in BGS Theorem 2.
    # The cubic field has three real embeddings, which preserve all exact
    # incidence tests. A single embedding suffices for these computations.
    symbol = symbols("y")
    root = CRootOf(symbol**3 - 3*symbol**2 - 18*symbol + 27, 0)
    field = QQ.algebraic_field(root)
    y = field.unit
    one = field.one
    two = field.convert(2)
    three = field.convert(3)
    x = field.convert(6) - y*y/three

    def rotate(point):
        return (point[2], point[0], point[1])

    def reflect(point):
        return (point[0], point[2], point[1])

    p1 = (x, y, three - x - y)
    p2 = tuple((three - coordinate) / two for coordinate in reflect(p1))
    first = [
        (field.zero, one, -one), p1, p2, (field.zero, field.zero, one),
        rotate(reflect(p2)), rotate(reflect(p1)),
    ]
    second = [rotate(point) for point in first]
    points = first + second + [rotate(point) for point in second] + [(one, one, one)]
    return field, [normalize(point) for point in points]


def data_for(points):
    determined = lines(points)
    ordinary = [line for line, group in determined.items() if len(group) == 2]
    triples = [line for line, group in determined.items() if len(group) == 3]
    return determined, ordinary, triples


def candidates(points, ordinary, triples):
    possible = {normalize(cross(a, b)) for a, b in combinations(ordinary, 2)}
    possible.difference_update(points)
    return {
        point: sum(not dot(line, point) for line in ordinary)
        - sum(not dot(line, point) for line in triples)
        for point in possible
    }


def one_extension(field, points):
    _, ordinary, triples = data_for(points)
    gains = candidates(points, ordinary, triples)
    best = max(gains.values(), default=0)
    if best < 2:
        raise ValueError("these seeds should admit an extension of gain at least two")
    records = []
    for point, gain in gains.items():
        if gain == best:
            assert len(data_for(points + [point])[2]) == len(triples) + best
            records.append([str(field.to_sympy(coordinate)) for coordinate in point])
    return {
        "old_triples": len(triples),
        "ordinary_lines": len(ordinary),
        "intersections_tested": len(gains),
        "maximum_after_addition": len(triples) + best,
        "maximizing_points": sorted(records),
    }


def delete_one_add_two(points, target):
    results = []
    for delete in range(len(points)):
        reduced = points[:delete] + points[delete + 1:]
        determined, ordinary, triples = data_for(reduced)
        gains = candidates(reduced, ordinary, triples)
        best_gain = max(1, max(gains.values(), default=0))
        required = target - len(triples) - 1 - best_gain
        if required < 2:
            raise ValueError("an eligible point can lie on fewer than two ordinary lines")
        eligible = [point for point, gain in gains.items() if gain >= required]
        found = 0
        best_total = None
        for p, q in combinations(eligible, 2):
            new_line = normalize(cross(p, q))
            on_connector = sum(not dot(new_line, r) for r in reduced)
            if new_line in determined:
                assert on_connector == len(determined[new_line])
            else:
                assert on_connector <= 1
            correction = 1 if on_connector in (1, 3) else -2 if on_connector == 2 else 0
            total = len(triples) + gains[p] + gains[q] + correction
            if total >= target:
                assert len(data_for(reduced + [p, q])[2]) == total
                found += 1
                best_total = total if best_total is None else max(best_total, total)
        results.append({
            "deleted_index": delete,
            "remaining_triples": len(triples),
            "largest_individual_gain": best_gain,
            "required_individual_gain": required,
            "eligible_points": len(eligible),
            "pairs_at_or_above_target": found,
            "maximum_at_or_above_target": best_total,
        })
    return results


def bgs_deletion_orbits(points, deleted_count):
    def image(index, turn, sign):
        return index if index == 18 else (sign * index + 6 * turn) % 18

    for i, (x, y, z) in enumerate(points):
        if (normalize((z, x, y)) != points[image(i, 1, 1)] or
                normalize((x, z, y)) != points[image(i, 0, -1)]):
            raise ValueError("The asserted BGS symmetries do not act on the seed coordinates")
    for deleted in combinations(range(len(points)), deleted_count):
        orbit = {tuple(sorted(image(i, turn, sign) for i in deleted))
                 for turn in range(3) for sign in (-1, 1)}
        if deleted == min(orbit):
            yield deleted, len(orbit)


def extension_gains(reduced, ordinary, triples, minimum_gain):
    crossings = Counter(normalize(cross(a, b)) for a, b in combinations(ordinary, 2))
    gains = []
    old_points = set(reduced)
    for point, pair_count in crossings.items():
        if point in old_points:
            continue
        through = (1 + isqrt(1 + 8 * pair_count)) // 2
        if through * (through - 1) // 2 != pair_count:
            raise ArithmeticError("Ordinary-line concurrency counts must be binomial")
        if through < minimum_gain:
            continue
        gain = through - sum(not dot(line, point) for line in triples)
        if gain >= minimum_gain:
            gains.append((gain, point))
    gains.sort(key=lambda entry: entry[0], reverse=True)
    return gains


def gain_combinations(gains, count, minimum, start=0):
    if count == 0:
        if minimum <= 0:
            yield ()
        return
    for i in range(start, len(gains) - count + 1):
        if sum(gain for gain, _ in gains[i:i + count]) < minimum:
            break
        for tail in gain_combinations(gains, count - 1, minimum - gains[i][0], i + 1):
            yield (gains[i], *tail)


def connector_correction(reduced, determined, added):
    connectors = lines(added)
    correction = 0
    for line, new_group in connectors.items():
        old_group = determined.get(line)
        old_count = len(old_group) if old_group is not None else int(
            any(not dot(line, point) for point in reduced)
        )
        new_count = len(new_group)
        correction += int(old_count + new_count == 3) - int(old_count == 3)
        correction -= new_count * (int(old_count == 2) - int(old_count == 3))
    return correction


def check_bgs_extensions(field, points, retained, target):
    """Check every twenty-point extension retaining the given BGS subset size."""
    deleted_count = len(points) - retained
    added_count = 20 - retained
    minimum_gain = target - 52 - (added_count - 1)
    if minimum_gain < 2:
        raise ValueError("An added point can lie on fewer than two old ordinary lines")
    results = []
    for deleted, orbit_size in bgs_deletion_orbits(points, deleted_count):
        reduced = [point for i, point in enumerate(points) if i not in deleted]
        determined, ordinary, triples = data_for(reduced)
        gains = extension_gains(reduced, ordinary, triples, minimum_gain)
        necessary_gain = target - len(triples) - comb(added_count, 2)
        tested = 0
        found = []
        for selected in gain_combinations(gains, added_count, necessary_gain):
            tested += 1
            added = [point for _, point in selected]
            count = len(triples) + sum(gain for gain, _ in selected)
            count += connector_correction(reduced, determined, added)
            if count >= target:
                assert len(data_for(reduced + added)[2]) == count
                found.append(dict(lines=count, points=[
                    [str(field.to_sympy(x)) for x in point] for point in added
                ]))
        results.append(dict(deleted=deleted, orbit_size=orbit_size, seed_triples=len(triples),
                            eligible=len(gains), tested=tested, extensions_at_target=found))
    if sum(record["orbit_size"] for record in results) != comb(len(points), deleted_count):
        raise ArithmeticError("The seed orbits must cover every choice of deleted points")
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int, choices=(16, 19))
    retention = parser.add_mutually_exclusive_group()
    retention.add_argument("--retain-seventeen", action="store_true")
    retention.add_argument("--retain-sixteen", action="store_true")
    args = parser.parse_args()
    if (args.retain_seventeen or args.retain_sixteen) and args.size != 19:
        parser.error("Retaining a seed subset requires the BGS nineteen-point seed")
    field, points = kuhne_sixteen() if args.size == 16 else bgs_nineteen()
    determined, _, triples = data_for(points)
    assert len(set(points)) == args.size
    assert max(map(len, determined.values())) == 3
    assert len(triples) == (37 if args.size == 16 else 52)
    if args.size == 19:
        expected = {t for t in combinations(range(18), 3) if sum(t) % 18 == 0}
        expected.update(tuple(sorted((k, -2*k % 18, 18))) for k in (1, 5, 7, 11, 13, 17))
        assert {tuple(sorted(determined[line])) for line in triples} == expected
    if args.retain_seventeen or args.retain_sixteen:
        retained = 17 if args.retain_seventeen else 16
        old_maximum = one_extension(field, points)["maximum_after_addition"]
        target = old_maximum + (1 if retained == 17 else 2)
        results = check_bgs_extensions(field, points, retained, target)
        found = [witness["lines"] for record in results for witness in record["extensions_at_target"]]
        summary = dict(size=19, retained=retained, target=target)
        if found or old_maximum == target - 1:
            summary["maximum"] = max(found, default=old_maximum)
        else:
            summary.update(lower_bound=old_maximum, upper_bound=target - 1)
        print(json.dumps(dict(summary, deletion_orbits=results), indent=2))
        return

    print(json.dumps({
        "size": args.size,
        "one_extension": one_extension(field, points),
        "delete_one_add_two_target": 40 if args.size == 16 else 56,
        "delete_one_add_two": delete_one_add_two(points, 40 if args.size == 16 else 56),
    }, indent=2))


if __name__ == "__main__":
    main()
