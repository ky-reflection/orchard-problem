"""Find order-independent quadratic gaps in an ordinary-leaf infinity chart."""

import argparse
from collections import Counter
from contextlib import nullcontext
from itertools import islice
import json
from pathlib import Path

from grid_positive_gaps import find_positive_gap_witness, positive_gap_clause


def chart_axes(axis_triples, infinity, vertices):
    finite = sorted(set(range(vertices)) - set(infinity))
    if len(set(infinity)) != 3 or len(finite) != vertices - 3 or len(finite) % 2 != 1:
        raise ValueError("The certificate requires three infinity points and one finite singleton per axis")
    finite_set = set(finite)
    ranks = []
    for axis, triples in zip(infinity[:2], axis_triples, strict=True):
        pairs = []
        for triple in triples:
            if len(triple) != 3 or axis not in triple or len(set(triple) & finite_set) != 2:
                raise ValueError("An axis pair must use two finite points and its stated infinity point")
            pairs.append(tuple(point for point in triple if point != axis))
        used = {point for pair in pairs for point in pair}
        if len(used) != len(finite) - 1 or 2 * len(pairs) != len(used):
            raise ValueError("Axis pairs must be disjoint and cover all except one finite point")
        classes = sorted(pairs + [tuple(finite_set - used)])
        labels = {p: i for i, group in enumerate(classes) for p in group}
        ranks.append(tuple(labels[p] for p in finite))
    canonical = (*finite, *infinity)
    return ranks, {point: i for i, point in enumerate(canonical)}


def quadratic_gap_clause(certificate, infinity, vertices, variables):
    """Normalize axes and verify a nonzero monomial or a same-sign sum of squares.

    All used ranks are distinct even without an ordering: merging any two
    axis classes would put three finite points and the axis point on a line.
    The enclosing chart excludes four collinear points.
    """
    directions = tuple(certificate["directions"])
    if sorted(directions) != sorted(infinity):
        raise ValueError("The certificate uses a different line at infinity")
    layout = certificate["axes"]
    ranks, forward = chart_axes(layout, directions, vertices)
    premises = {tuple(triple) for axis in layout for triple in axis}
    if not premises <= variables.keys():
        raise ValueError("Unknown axis premise in quadratic gap certificate")
    ranked = {tuple(sorted(forward[p] for p in triple)): literal for triple, literal in variables.items()}
    gap = positive_gap_clause(certificate["identity"], *ranks, 1, ranked, ordered=False)
    return tuple(sorted(set(gap) | {-variables[triple] for triple in premises}))


def find_certificate(triples, infinity, vertices):
    parts = {p: [] for p in infinity}
    for triple in triples:
        directions = set(triple) & parts.keys()
        if len(directions) == 1:
            axis, = directions
            parts[axis].append(triple)
    for start in range(3):
        directions = tuple(infinity[(start + i) % 3] for i in range(3))
        axes = [parts[axis] for axis in directions[:2]]
        ranks, forward = chart_axes(axes, directions, vertices)
        ranked = sorted(tuple(sorted(forward[p] for p in triple)) for triple in triples)
        if witness := find_positive_gap_witness(ranked, *ranks, 1, ordered=False):
            return {"directions": directions, "axes": axes, "identity": witness}
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="JSONL incidence models with triples and infinity fields")
    parser.add_argument("--output", type=Path, help="write regenerated exact identities")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify", action="store_true", help="replay the identities in the source file")
    mode.add_argument("--checkpoint", action="store_true", help="read a solver checkpoint with a chart header")
    parser.add_argument("--limit", type=int)
    parser.add_argument("--start", type=int, default=0, help="skip this many incidence models")
    args = parser.parse_args()
    if args.start < 0 or (args.limit is not None and args.limit < 1):
        parser.error("The model offset must be nonnegative and a supplied limit must be positive")
    checked = Counter()
    with args.source.open(encoding="utf-8") as stream, \
            (args.output.open("x", encoding="utf-8") if args.output else nullcontext()) as output:
        chart = json.loads(next(stream))["graph"] if args.checkpoint else None
        stop = None if args.limit is None else args.start + args.limit
        for line in islice(stream, args.start, stop):
            record = json.loads(line)
            if chart is not None:
                record = {"triples": record, "infinity": chart["infinity_triple"], "vertices": chart["vertices"]}
            triples = tuple(tuple(t) for t in record["triples"])
            infinity = tuple(record["infinity"])
            vertices = record.get("vertices", len({p for triple in triples for p in triple}))
            certificate = record["quadratic_gap"] if args.verify else find_certificate(triples, infinity, vertices)
            checked["models"] += 1
            if certificate is None:
                continue
            literals = {t: i for i, t in enumerate(triples, 1)}
            quadratic_gap_clause(certificate, infinity, vertices, literals)
            checked["exact_identities"] += 1
            if output:
                print(json.dumps(dict(record, quadratic_gap=certificate), separators=(",", ":")), file=output)
    print(dict(checked), flush=True)


if __name__ == "__main__":
    main()
