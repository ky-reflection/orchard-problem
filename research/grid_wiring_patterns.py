"""Enumerate triple crossing sets of a wiring segment at a fixed ordinary budget."""

from functools import cache
from itertools import combinations, product
import json
import subprocess


@cache
def triple_indices(size):
    triples = tuple(combinations(range(size), 3))
    return triples, {triple: 1 << i for i, triple in enumerate(triples)}


class PatternBudget(Exception):
    pass


def sector_patterns(initial, ordinary, limit=160, states=600000):
    visited = 0
    _, triple_bit = triple_indices(len(initial))

    @cache
    def solve(order, left, inversions, wrong_parity):
        nonlocal visited
        visited += 1
        if visited > states:
            raise PatternBudget
        if left > inversions or (inversions - left) % 3 or wrong_parity > 2 * left:
            return frozenset()
        if inversions == 0:
            return frozenset((0,))

        first = next(i for i, a in enumerate(order) if a != i)
        last = first
        largest = order[first]
        while largest > last:
            last += 1
            largest = max(largest, order[last])
        patterns = set()
        for i in range(first, last):
            if left and order[i] > order[i + 1]:
                swapped = order[:i] + order[i:i + 2][::-1] + order[i + 2:]
                wrong = ((i ^ order[i]) & 1) + (((i + 1) ^ order[i + 1]) & 1)
                patterns.update(solve(swapped, left - 1, inversions - 1, wrong_parity + 2 - 2 * wrong))
            if i + 2 <= last and order[i] > order[i + 1] > order[i + 2]:
                triple = tuple(sorted(order[i:i + 3]))
                swapped = order[:i] + order[i:i + 3][::-1] + order[i + 3:]
                patterns.update(p | triple_bit[triple] for p in solve(swapped, left, inversions - 3, wrong_parity))
            if len(patterns) > limit:
                raise PatternBudget
        return frozenset(patterns)

    try:
        inversions = sum(a > b for i, a in enumerate(initial) for b in initial[i + 1:])
        wrong_parity = sum((i ^ a) & 1 for i, a in enumerate(initial))
        return solve(initial, ordinary, inversions, wrong_parity)
    finally:
        solve.cache_clear()


def replay_sector(executable, order, ordinary, limit, states):
    arguments = [str(executable.resolve()), *map(str, (len(order), ordinary, states, limit))]
    run = subprocess.run(arguments, input=" ".join(map(str, order)) + "\n",
                         text=True, capture_output=True, check=True)
    result = json.loads(run.stdout)
    if result["status"] == "budget":
        raise PatternBudget
    if result["status"] != "complete":
        raise ValueError("Unexpected native pattern replay status")
    _, triple_bit = triple_indices(len(order))
    return frozenset(sum(triple_bit[tuple(triple)] for triple in pattern)
                     for pattern in result["patterns"])


def crossing_patterns(ranks, lower, sectors, ordinary=11, limit=160, states=600000, replay=None):
    """Return all finite triple sets compatible with these sector orders."""
    remaining = ordinary - sum(lower)
    if remaining < 0:
        return ()
    if remaining % 3:
        raise ValueError("The sector lower bounds have incompatible crossing residues")
    choices = []
    wires = range(len(ranks))
    triples, _ = triple_indices(len(ranks))
    for (a, b, sign), minimum in zip(sectors, lower):
        entering = sorted(wires, key=lambda i: (ranks[i][a], sign * ranks[i][b]))
        leaving = sorted(wires, key=lambda i: (sign * ranks[i][b], ranks[i][a]))
        labels = {point: i for i, point in enumerate(leaving)}
        permutation = tuple(labels[point] for point in entering)
        options = {}
        for count in range(minimum, minimum + remaining + 1, 3):
            masks = (sector_patterns(permutation, count, limit, states) if replay is None else
                     replay_sector(replay, permutation, count, limit, states))
            options[count] = [
                frozenset(tuple(sorted(leaving[i] for i in t)) for j, t in enumerate(triples)
                          if mask & (1 << j))
                for mask in masks
            ]
        choices.append(options)

    result = set()
    for counts in product(*(options.keys() for options in choices)):
        if sum(counts) != ordinary:
            continue
        for patterns in product(*(options[count] for options, count in zip(choices, counts))):
            result.add(tuple(sorted(frozenset.union(*patterns))))
            if len(result) > limit:
                raise PatternBudget
    return tuple(sorted(result))
