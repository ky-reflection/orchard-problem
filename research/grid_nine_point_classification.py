"""Enumerate and check the incidence types of nine-point, ten-triple sets."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
import json

from classical_extensions import lines
from grid_incidence_obstructions import eight_point_obstruction, pascal_hexagons
from grid_nine_point_obstructions import find_nine_point_obstruction, verify_nine_point_patterns
from leave_incidence_sat import initialize, model_table


POINTS = tuple(range(9))
PAIRS = frozenset(combinations(POINTS, 2))
ORDINARY_GRAPHS = (
    ((0, 1), (0, 5), (1, 2), (2, 3), (3, 4), (4, 5)),
    ((0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)),
    ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4)),
)
REALIZATION = ((1, 0, 1), (1, 1, 1), (0, 1, 1), (-1, 0, 1), (-1, -1, 1), (0, -1, 1),
               (0, 1, 0), (1, 0, 0), (1, 1, 0))
# Type A1 in The Orchard Problem (1974), Theorem 6, with labels starting at zero.
BURR_GRUENBAUM_SLOANE = ((0, 2, 4), (0, 3, 6), (0, 7, 8), (1, 3, 8), (1, 4, 7), (1, 5, 6),
                       (2, 5, 8), (2, 6, 7), (3, 5, 7), (4, 6, 8))


def relabel(groups, image):
    return tuple(sorted(tuple(sorted(image[p] for p in group)) for group in groups))


def graph_relabelings(source, target):
    """Enumerate the point permutations taking one ordinary graph to the other."""
    src_degrees = Counter(p for edge in source for p in edge)
    dst_degrees = Counter(p for edge in target for p in edge)
    degrees = sorted({src_degrees[p] for p in POINTS} | {dst_degrees[p] for p in POINTS})
    slots = [tuple(p for p in POINTS if src_degrees[p] == degree) for degree in degrees]
    destinations = [tuple(p for p in POINTS if dst_degrees[p] == degree) for degree in degrees]
    if tuple(map(len, slots)) != tuple(map(len, destinations)):
        return
    order = tuple(p for group in slots for p in group)
    for groups in product(*(permutations(group) for group in destinations)):
        image = dict(zip(order, (p for group in groups for p in group)))
        if relabel(source, image) == target:
            yield tuple(image[p] for p in POINTS)


def triangle_partitions(ordinary):
    """Partition each nonordinary pair into one of ten triples."""
    bits = {pair: 1 << index for index, pair in enumerate(sorted(PAIRS.difference(ordinary)))}
    incident = {bit: [] for bit in bits.values()}
    for triple in combinations(POINTS, 3):
        pairs = tuple(combinations(triple, 2))
        if all(pair in bits for pair in pairs):
            mask = sum(bits[pair] for pair in pairs)
            for pair in pairs:
                incident[bits[pair]].append((triple, mask))

    def complete(pending, chosen):
        if not pending:
            yield tuple(sorted(chosen))
            return
        options = ([entry for entry in rows if entry[1] & pending == entry[1]]
                   for bit, rows in incident.items() if bit & pending)
        for triple, mask in min(options, key=len):
            yield from complete(pending ^ mask, (*chosen, triple))

    yield from complete(sum(bits.values()), ())


def check_realization():
    points = [tuple(map(Fraction, point)) for point in REALIZATION]
    incidences = tuple(lines(points).values())
    triples = tuple(sorted(tuple(sorted(group)) for group in incidences if len(group) == 3))
    if len(triples) != 10 or max(map(len, incidences)) != 3:
        raise ArithmeticError("The rational realization must have ten triples and no four collinear points")
    ordinary = tuple(sorted(tuple(sorted(group)) for group in incidences if len(group) == 2))
    return ordinary, triples


def verify_classification():
    """Check exhaustiveness, real obstructions, and an exact rational realization."""
    verify_nine_point_patterns()
    witness_edges, witness_triples = check_realization()
    result = []
    for edges in ORDINARY_GRAPHS:
        automorphisms = tuple(graph_relabelings(edges, edges))
        classes = Counter(min(relabel(triples, image) for image in automorphisms)
                          for triples in triangle_partitions(edges))
        realized = {relabel(witness_triples, image) for image in graph_relabelings(witness_edges, edges)}
        graph = dict(vertices=9, edges=edges)
        variables, _ = initialize(graph)
        for triples, count in sorted(classes.items()):
            third = model_table(triples, variables, graph)
            if nine := find_nine_point_obstruction(third, triples):
                disposition = nine[0]
            elif eight_point_obstruction(third):
                disposition = "eight_point_obstruction"
            elif triples in realized:
                disposition = "rational_realization"
                finite = {p for edge in edges for p in edge}
                infinity = set(POINTS) - finite
                if any(set(triple) <= finite for triple in triples):
                    raise ArithmeticError("The realized type has three collinear finite points")
                if not any(set(points) == finite and set(axes) == infinity
                           for points, axes in pascal_hexagons(third, triples)):
                    raise ArithmeticError("The realized type must contain the conic hexagon")
            else:
                raise ArithmeticError(f"There is no disposition for {triples}")
            if (triples in realized) != (disposition == "rational_realization"):
                raise ArithmeticError("An obstruction rejects the rational realization")
            result.append(dict(ordinary=edges, triples=triples, labelled_partitions=count, disposition=disposition))
    if sorted(record["disposition"] for record in result) != [
        "eight_point_obstruction", "nine_point_projection", "nine_point_squares", "rational_realization"
    ]:
        raise ArithmeticError("The enumeration must classify four incidence types")
    historical_edges = tuple(sorted(PAIRS - {pair for triple in BURR_GRUENBAUM_SLOANE for pair in combinations(triple, 2)}))
    historical = [record["disposition"] for record in result
                  if any(relabel(BURR_GRUENBAUM_SLOANE, image) == record["triples"]
                         for image in graph_relabelings(historical_edges, record["ordinary"]))]
    if historical != ["nine_point_squares"]:
        raise ArithmeticError(f"The 1974 incidence type differs from the square obstruction: {historical}")
    return dict(types=result, rational_realization=REALIZATION, burr_gruenbaum_sloane_theorem_6=historical[0])


if __name__ == "__main__":
    print(json.dumps(verify_classification(), separators=(",", ":")))
