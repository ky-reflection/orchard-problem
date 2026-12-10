"""Reject straight-line realizations of retained two-sector orders at twenty points."""

import argparse
from collections import Counter
from csv import DictReader
from itertools import combinations
import json
from pathlib import Path

from grid_direction_symmetry import axis_matchings, cells_for
from grid_incidence_obstructions import (
    conic_obstruction, eight_point_obstruction, excluded_leaf_chart, fano_plane, forcing_cubic,
)
from grid_six_direct_census import rank_permutations
from grid_six_models import desargues_violations, pappus_violations
from grid_wiring_patterns import crossing_patterns, PatternBudget


SECTORS = ((0, 1, 1), (0, 1, -1))


def ordinary_lower(permutation):
    parity = sum((i ^ wire) & 1 for i, wire in enumerate(permutation)) // 2
    inversions = sum(a > b for a, b in combinations(permutation, 2))
    return parity + (inversions - parity) % 3


def incidence_obstruction(finite_triples, fixed_triples, point_count, checked_support=None):
    triples = (*finite_triples, *fixed_triples)
    third = [[-1] * point_count for _ in range(point_count)]
    for a, b, c in triples:
        for i, j, k in ((a, b, c), (a, c, b), (b, c, a)):
            if third[i][j] >= 0:
                raise ValueError("A wired crossing list repeats a point pair")
            third[i][j] = third[j][i] = k
    pappus = next(pappus_violations(third, triples), None)
    if pappus is not None:
        return dict(pappus=pappus)
    desargues = next(desargues_violations(third), None)
    if desargues is not None:
        return dict(pappus=None, desargues=desargues)
    if (fano := fano_plane(third)) is not None:
        return dict(pappus=None, fano=fano)
    if (eight := eight_point_obstruction(third)) is not None:
        return dict(pappus=None, eight_points=eight)
    if point_count == 20 and len(triples) == 58:
        if (chart := excluded_leaf_chart(third, checked_support)) is not None:
            return dict(pappus=None, excluded_chart=chart)
        if (conic := conic_obstruction(third, triples)) is not None:
            return dict(pappus=None, conic=conic)
        if (cubic := forcing_cubic(third, triples, no_four=True)) is not None:
            return dict(pappus=None, cubic=cubic)
        try:
            from grid_log_distances import equal_distance_obstruction
        except ModuleNotFoundError as error:
            if error.name != "flint":
                raise
        else:
            leaves = {i for i, row in enumerate(third) if row.count(-1) == 2}
            ordered = tuple(sorted(triples))
            for infinity in ordered:
                if set(infinity) <= leaves:
                    proof = equal_distance_obstruction(ordered, infinity, point_count)
                    if proof is not None:
                        return dict(pappus=None, log_distances=dict(infinity=infinity, certificate=proof))
        from grid_projective_construction import polynomial_obstruction
        if (proof := polynomial_obstruction(triples, point_count)) is not None:
            return dict(pappus=None, construction=proof)
    return dict(pappus=None)


def affine_grid(positions):
    import sympy as sp

    width = max(max(pair) for pair in positions) + 1
    x = (sp.S.Zero, *sp.symbols(f"x1:{width - 1}"), sp.S.One)
    y = (sp.S.Zero, *sp.symbols(f"y1:{width - 1}"), sp.S.One)
    return x, y


def algebra_obstruction(positions, triples):
    from grid_global import determinants, groebner

    x, y = affine_grid(positions)
    equations = determinants([(x[a], y[b]) for a, b in positions])
    basis = groebner([equations[t] for t in triples], (*x[1:-1], *y[1:-1]))
    if list(basis) == [1]:
        return dict(unit_ideal=True)
    for axis, coordinates in enumerate((x, y)):
        for lower, upper in combinations(range(len(coordinates)), 2):
            if basis.reduce(coordinates[upper] - coordinates[lower])[1] == 0:
                return dict(axis=axis, equal_ranks=(lower, upper))
    return None


def verify_identity(positions, triples, identity):
    import sympy as sp

    axes = affine_grid(positions)
    axis = identity["axis"]
    lower, upper = identity["equal_ranks"]
    scale = identity["scale"]
    if (axis not in (0, 1) or not 0 <= lower < upper < len(axes[axis])
            or type(scale) is not int or scale <= 0):
        raise ValueError("The identity must give equality of two distinct ranks")
    variables = (*axes[0][1:-1], *axes[1][1:-1])
    x, y = axes
    points = [(x[a], y[b]) for a, b in positions]
    terms = []
    for record in identity["terms"]:
        triple = tuple(record["triple"])
        if triple not in triples:
            return None
        coefficients = record["coefficients"]
        if len(coefficients) != len(variables) + 1 or not all(type(c) is int for c in coefficients):
            raise ValueError("Expected integer coefficients of an affine polynomial")
        multiplier = sum(c * v for c, v in zip(coefficients, (1, *variables)))
        a, b, c = (points[i] for i in triple)
        determinant = (b[0] - a[0]) * (c[1] - a[1]) - (c[0] - a[0]) * (b[1] - a[1])
        terms.append(multiplier * determinant)
    target = scale * (axes[axis][upper] - axes[axis][lower])
    if sp.expand(sum(terms) - target) != 0:
        raise ValueError("The determinant combination does not imply the asserted equality")
    return dict(axis=axis, equal_ranks=(lower, upper), identity=True)


def check(cycles, x, y, target, states, limit, algebra=False, identity=None, pattern_replay=None):
    cells = cells_for(cycles)
    positions = [(x.index(a), y.index(b)) for a, b in cells]
    lower = tuple(ordinary_lower(p) for p in rank_permutations(cycles, x, y))
    try:
        patterns = crossing_patterns(positions, lower, SECTORS,
                                     ordinary=189 - 3 * target, states=states, limit=limit,
                                     replay=pattern_replay)
    except PatternBudget:
        return dict(lower=lower, status="budget")

    fixed_triples = [
        (a, b, direction) for direction, mates in enumerate(axis_matchings(cycles), len(cells))
        for a, b in enumerate(mates) if a < b
    ]
    certificates = []
    all_excluded = True
    ordinary_cap = 5 if target == 59 else 7
    for pattern in patterns:
        if len(pattern) + len(fixed_triples) != target:
            raise ArithmeticError("The crossing list has the wrong number of triples")
        finite_degrees = Counter(point for triple in pattern for point in triple)
        # The two fixed direction triples use four of each finite point's 19 pairs.
        excess_degrees = [(i, 15 - 2 * finite_degrees[i]) for i in range(len(cells))
                          if 15 - 2 * finite_degrees[i] > ordinary_cap]
        high_degree_pair = {i for i in range(len(cells)) if 15 - 2 * finite_degrees[i] == 7}
        if target == 58 and len(high_degree_pair) == 2 and any(
            high_degree_pair.issubset(t) for t in (*pattern, *fixed_triples)
        ):
            obstruction = dict(pappus=None, high_degree_pair=sorted(high_degree_pair))
        else:
            obstruction = incidence_obstruction(pattern, fixed_triples, len(cells) + 2, cycles)
        certificate = dict(finite_triples=pattern, excess_degrees=excess_degrees, **obstruction)
        excluded = bool(any(obstruction.values()) or excess_degrees)
        if not excluded:
            outcome = verify_identity(positions, pattern, identity) if identity is not None else None
            if outcome is None and algebra:
                outcome = algebra_obstruction(positions, pattern)
            if outcome is not None:
                certificate["algebra"] = outcome
                excluded = True
        all_excluded &= excluded
        certificates.append(certificate)
    status = "excluded" if all_excluded else "open"
    return dict(lower=lower, status=status, patterns=certificates)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("support")
    parser.add_argument("candidates", type=Path)
    parser.add_argument("--target", type=int, choices=(58, 59), default=59)
    parser.add_argument("--states", type=int, default=1200000)
    parser.add_argument("--patterns", type=int, default=1500)
    parser.add_argument("--algebra", action="store_true", help="check the rational incidence ideal")
    parser.add_argument("--identity", type=Path, help="verify a determinant identity for one retained order")
    parser.add_argument("--pattern-replay", type=Path, help="path to the native sector pattern enumerator")
    args = parser.parse_args()
    cycles = tuple(map(int, args.support.split("+")))
    if sum(cycles) != 9 or min(cycles) < 2:
        parser.error("An ordinary line at infinity requires a nine-row grid support")
    identity = json.loads(args.identity.read_text()) if args.identity is not None else None
    verified = False
    with args.candidates.open() as stream:
        for record in DictReader(stream):
            x, y = (tuple(map(int, record[axis].split())) for axis in ("rows", "columns"))
            if sorted(x) != list(range(9)) or sorted(y) != list(range(9)):
                raise ValueError("Each order must permute all nine labels")
            if "first_sector" in record:
                sectors = tuple(tuple(map(int, record[field].split())) for field in ("first_sector", "second_sector"))
                if sectors != tuple(rank_permutations(cycles, x, y)):
                    raise ValueError("Sector permutations disagree with the coordinate ranks")
            order = int(record["order"])
            proof = identity if identity is not None and order == identity["order"] else None
            result = check(cycles, x, y, args.target, args.states, args.patterns,
                           args.algebra, proof, args.pattern_replay)
            verified |= any(p.get("algebra", {}).get("identity") for p in result.get("patterns", ()))
            result.update(order=order, support=args.support, target=args.target)
            print(json.dumps(result, sort_keys=True), flush=True)
    if identity is not None and not verified:
        raise ValueError("The supplied identity was not verified for any retained pattern")


if __name__ == "__main__":
    main()
