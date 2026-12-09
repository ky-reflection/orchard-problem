"""List the incidence patterns needed for 58 lines with 18 retained coset points."""

from itertools import combinations
import json


ORDER = 19


def matchings(removed, retained):
    tangents = [(i, (i, -2*i % ORDER)) for i in range(1, ORDER)
                if removed not in (i, -2*i % ORDER)]
    chords = [pair for pair in combinations(sorted(retained), 2) if (sum(pair) + removed) % ORDER == 0]
    candidates = []
    for selected in combinations(tangents, 6):
        sources = tuple(source for source, _ in selected)
        if sum(sources) % ORDER:
            continue
        covered = {point for _, pair in selected for point in pair}
        if len(covered) != 12:
            continue
        tangent_pairs = {tuple(sorted(pair)) for _, pair in selected}
        for chord in chords:
            if covered.isdisjoint(chord):
                candidates.append((sources, chord, tangent_pairs | {chord}, covered | set(chord)))
    return candidates


def check_deletion(removed):
    retained = set(range(ORDER)) - {removed}
    old_triples = sum(sum(triple) % ORDER == 0 for triple in combinations(sorted(retained), 3))
    results = []
    if old_triples == 43:
        candidates = matchings(removed, retained)
        for first, second in combinations(candidates, 2):
            sources, chords, pairs, covered = zip(first, second)
            if not pairs[0].isdisjoint(pairs[1]):
                continue
            connector = retained - covered[0] - covered[1]
            if connector:
                results.append(dict(sources=sources, chords=chords, connector=sorted(connector)))
    elif old_triples + 15 >= 58:
        raise ArithmeticError("The retained triple count allows an unmodeled matching size")
    return dict(removed=removed, old_triples=old_triples, possible_matchings=results)


def main():
    results = [check_deletion(removed) for removed in range(ORDER)]
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
