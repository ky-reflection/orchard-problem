"""Test 20-point extensions retaining 18 points from a closed coset of size 20 or 21."""

import argparse
from dataclasses import dataclass
from functools import reduce
from itertools import combinations, product
import json


SIZE = 20


def cyclic(left, right):
    return (left + right) % SIZE


def split(left, right):
    return 4 * ((left // 4 + right // 4) % 5) + ((left % 4) ^ (right % 4))


def cyclic21(left, right):
    return (left + right) % 21


@dataclass(frozen=True)
class LineSet:
    label: int
    endpoints: int

    @classmethod
    def from_pair(cls, index, pair):
        return cls(1 << index, sum(1 << point for point in pair))


def possible_matchings(tangents, pencils, minimum, add, polar_sum):
    choices = [[] for _ in range(7 + len(pencils))]
    for size in range(max(0, minimum - len(pencils)), 7):
        for selected in combinations(tangents, size):
            vertices = 0
            for _, line in selected:
                if vertices & line.endpoints:
                    break
                vertices |= line.endpoints
            else:
                if polar_sum is not None and size == 6 and reduce(add, (i for i, _ in selected), 0) != polar_sum:
                    continue
                labels = sum(line.label for _, line in selected)
                for chords in product(*pencils):
                    count = size + sum(bool(line.label) for line in chords)
                    if count < minimum:
                        continue
                    endpoints = vertices
                    for chord in chords:
                        if endpoints & chord.endpoints:
                            break
                        endpoints |= chord.endpoints
                    else:
                        choices[count].append(LineSet(labels | sum(line.label for line in chords),
                                                      endpoints))
    return choices


def check_deletion(deleted, triples, tangents, add, size, target, polar_sum):
    removed = set(deleted)
    retained = set(range(size)) - removed
    old_count = sum(removed.isdisjoint(triple) for triple in triples)
    gain = target - old_count
    tangents = [(i, pair) for i, pair in tangents if removed.isdisjoint(pair)]
    result = dict(deleted=deleted, seed_triples=old_count, retained_tangents=len(tangents),
                  matchings=0, pairs=0)
    if min(12, len(tangents)) + 2*len(deleted) + 1 < gain:
        return result

    tangent_lines = [(point, LineSet.from_pair(index, pair))
                     for index, (point, pair) in enumerate(tangents)]
    pencils = []
    line_index = len(tangents)
    for point in deleted:
        pencil = [LineSet(0, 0)]
        for triple in triples:
            if point in triple and sum(p in removed for p in triple) == 1:
                pencil.append(LineSet.from_pair(line_index, (p for p in triple if p != point)))
                line_index += 1
        pencils.append(pencil)

    choices = possible_matchings(tangent_lines, pencils, gain - 7 - len(deleted), add, polar_sum)
    all_retained = sum(1 << point for point in retained)
    result["matchings"] = sum(map(len, choices))
    for first_count, first_choices in enumerate(choices):
        for second_count in range(max(first_count, gain - first_count - 1), len(choices)):
            need_connector = first_count + second_count < gain
            for first, second in product(first_choices, choices[second_count]):
                if first.label & second.label:
                    continue
                if need_connector and (first.endpoints | second.endpoints) == all_retained:
                    continue
                if first_count == second_count and first.label >= second.label:
                    continue
                result["pairs"] += 1
    return result


def check_group(add, target, require_polar, size=SIZE, triple_sum=0):
    points = range(size)
    opposite = [next(right for right in points if add(left, right) == triple_sum) for left in points]
    triples = [triple for triple in combinations(points, 3) if reduce(add, triple, 0) == triple_sum]
    targets = [opposite[add(i, i)] for i in points]
    tangents = [(i, (i, j)) for i, j in enumerate(targets) if i != j]
    flexes = size - len(tangents)
    assert len(triples) == (size*size - 3*size + 2*flexes)//6
    assert len({frozenset(pair) for _, pair in tangents}) == len(tangents)
    polar_sum = add(triple_sum, triple_sum) if require_polar else None
    return [check_deletion(deleted, triples, tangents, add, size, target, polar_sum)
            for deleted in combinations(points, size - 18)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, choices=(20, 21), default=20)
    parser.add_argument("--target", type=int, choices=(57, 58, 59), default=58)
    parser.add_argument("--ignore-polar", action="store_true",
                        help="omit the source-sum condition as a comparison")
    args = parser.parse_args()
    require_polar = not args.ignore_polar
    if args.size == 20:
        groups = {name: check_group(add, args.target, require_polar)
                  for name, add in (("Z20", cyclic), ("Z5 x Z2 x Z2", split))}
    else:
        groups = {f"Z21/{shift}": check_group(cyclic21, args.target, require_polar, 21, shift)
                  for shift in range(3)}
    print(json.dumps(dict(target=args.target, polar=require_polar, groups=groups), indent=2))


if __name__ == "__main__":
    main()
