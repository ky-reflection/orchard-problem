"""Keep a representative of the coordinate orders related by a grid automorphism."""

from itertools import combinations

import z3

from grid_direction_symmetry import axis_matchings
from grid_orbit_search import automorphisms


def restrict_orders(solver, order, cycles, mates, representatives):
    axes = axis_matchings(cycles)
    features = [(axis, a, b) for axis, points in enumerate(representatives) for a, b in combinations(points, 2)]
    anchor = next(a for a, mate in enumerate(mates) if mate >= 0)

    def sign(axis, a, b):
        increasing = order.pairs[min(a, b), max(a, b)][axis]
        return increasing if a < b else z3.Not(increasing)

    original_anchor = sign(0, anchor, mates[anchor])
    original = [sign(axis, a, b) == original_anchor for axis, a, b in features]
    for image in automorphisms((*axes, mates)):
        if all(a == b for a, b in enumerate(image)):
            continue
        # The two complete matchings can be exchanged. The partial diagonal
        # matching keeps its direction, with x-y changing sign under the exchange.
        swap = image[axes[0][0]] != axes[0][image[0]]
        orientation = sign(int(swap), image[anchor], image[mates[anchor]])
        relabeled = []
        for axis, a, b in features:
            old_axis = 1 - axis if swap and axis < 2 else axis
            value = sign(old_axis, image[a], image[b])
            if swap and axis == 2:
                value = z3.Not(value)
            relabeled.append(value == orientation)
        at_least = z3.BoolVal(True)
        for a, b in reversed(list(zip(original, relabeled))):
            if not a.eq(b):
                at_least = z3.Or(z3.And(a, z3.Not(b)), z3.And(a == b, at_least))
        solver.add(at_least)
