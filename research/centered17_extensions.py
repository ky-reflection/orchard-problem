"""Exclude 58 lines in extensions of seventeen retained centered coset points."""

import argparse
from functools import cache
from itertools import combinations
import json

from sympy import Matrix, Poly, QQ, expand, groebner, symbols

from cyclic18_tangencies import centered_model


def tangent_partitions(tangents):
    """Partition the tangent edges into three matchings of size two through six."""
    groups = [[], [], []]
    endpoints = [set(), set(), set()]

    def visit(index, used):
        if index == len(tangents):
            if all(len(group) >= 2 for group in groups):
                yield tuple(tuple(group) for group in groups)
            return
        edge = tangents[index]
        for color in range(min(used + 1, len(groups))):
            group = groups[color]
            vertices = endpoints[color]
            if len(group) == 6 or not vertices.isdisjoint(edge):
                continue
            group.append(edge)
            vertices.update(edge)
            yield from visit(index + 1, max(used, color + 1))
            group.pop()
            vertices.difference_update(edge)

    yield from visit(0, 0)


def concurrence_checker(replay):
    x, y, points, family, nonzero = centered_model()
    curve = groebner([family], x, y, domain=QQ, order="grevlex")
    inverse = symbols("inverse")

    def reduce(expression):
        return curve.reduce(expand(expression))[1]

    def projective(vector):
        reduced = [reduce(entry) for entry in vector]
        if replay:
            return Matrix(reduced)
        entries = [Poly(entry, x, y, domain=QQ) for entry in reduced]
        common = entries[0].gcd(entries[1]).gcd(entries[2])
        # A valid line or intersection has some nonzero coordinate, so
        # cancelling a common polynomial factor preserves its point.
        return Matrix([entry.exquo(common).as_expr() for entry in entries]) if not common.is_zero else Matrix(reduced)

    @cache
    def line(pair):
        a, b = pair
        return projective(points[a].cross(points[b]))

    @cache
    def tangent_center(group):
        a, b, *rest = group
        center = projective(line(a).cross(line(b)))
        return center, tuple(reduce(center.dot(line(pair))) for pair in rest)

    @cache
    def excludes(group, chord):
        center, restrictions = tangent_center(group)
        equations = [family, *restrictions, reduce(center.dot(line(chord)))]
        if replay:
            return list(groebner([*equations, inverse * nonzero - 1], inverse, x, y,
                                 domain=QQ, order="grevlex")) == [1]
        basis = groebner(equations, x, y, domain=QQ, order="grevlex")
        power = basis.reduce(nonzero)[1]
        for _ in range(9):
            if not power:
                return True
            power = basis.reduce(expand(power * nonzero))[1]
        return not power

    return excludes


def check(replay):
    excludes = concurrence_checker(replay)
    old_triples = [t for t in combinations(range(18), 3) if sum(t) % 18 == 0]
    all_tangents = [(i, -2*i % 18) for i in range(18) if i % 6]
    covered = set()
    reports = []
    for removed in range(18):
        if removed in covered:
            continue
        orbit = {(sign * removed + shift) % 18 for sign in (-1, 1) for shift in (0, 6, 12)}
        covered.update(orbit)
        tangents = [t for t in all_tangents if removed not in t]
        chords = [tuple(i for i in triple if i != removed) for triple in old_triples if removed in triple]
        old_count = len(old_triples) - len(chords)
        upper = old_count + len(tangents) + 6
        report = dict(removed=removed, orbit_size=len(orbit), retained_triples=old_count,
                      remaining_tangents=len(tangents), elementary_upper=upper)
        if upper == 58:
            partitions = 0
            retained = []
            for groups in tangent_partitions(tangents):
                partitions += 1
                for group in groups:
                    vertices = {point for edge in group for point in edge}
                    if not any(vertices.isdisjoint(chord) and not excludes(group, chord) for chord in chords):
                        break
                else:
                    retained.append(groups)
            report.update(partitions=partitions, retained=retained)
        elif upper > 57:
            raise ArithmeticError("The elementary upper bound must leave only the equality case at 58")
        reports.append(report)
    if len(covered) != 18:
        raise ArithmeticError("Every deleted point must occur in one of the checked orbits")
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="invert the nonzero factor without coordinate cancellation")
    args = parser.parse_args()
    cases = check(args.replay)
    excluded = all(not record.get("retained") for record in cases)
    print(json.dumps(dict(excludes_58=excluded, deletion_cases=cases), indent=2))
    if not excluded:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
