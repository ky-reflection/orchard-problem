"""Compare grid supports after changing the saturated points at infinity."""

from grid_direction_symmetry import axis_matchings, cells_for
from grid_global import pivot_matchings


# Prefer the supports with fewer classes in the six-diagonal universe.
SUPPORT_ORDER = {(2, 2, 3): 0, (3, 4): 1, (2, 5): 2, (7,): 3}


def chart_support(first, second, infinity):
    remaining = set(range(17)) - set(infinity)
    sizes = []
    while remaining:
        a = next(iter(remaining))
        size = 0
        while a in remaining:
            b = first[a]
            remaining.remove(a)
            remaining.remove(b)
            a = second[b]
            size += 1
        sizes.append(size)
    return tuple(sorted(sizes))


def supported_pencils(cycles, mates):
    """List pivot matchings that do not give a preferred support with an old axis."""
    rank = SUPPORT_ORDER[cycles]
    if rank == 0:
        return
    cells = cells_for(cycles)
    axes = axis_matchings(cycles)
    first = axes[0] + (-1, 16, 15)
    second = axes[1] + (16, -1, 14)
    for pivot, diagonal_mate in enumerate(mates):
        if diagonal_mate < 0:
            continue
        axis_mates = (axes[0][pivot], axes[1][pivot])
        pencil = [-1] * 17
        for p, q in zip((14, 15, 16), (*axis_mates, diagonal_mate)):
            pencil[p] = q
            pencil[q] = p
        retained = ([], [])
        total = 0
        for matching in pivot_matchings(cells, pivot, mates):
            total += 1
            for a, b in matching:
                pencil[a] = b
                pencil[b] = a
            for direction, (old, mate) in enumerate(zip((first, second), axis_mates)):
                support = chart_support(old, pencil, (14 + direction, pivot, mate))
                if SUPPORT_ORDER[support] >= rank:
                    retained[direction].append(matching)
        for mate, admissible in zip(axis_mates, retained):
            if len(admissible) < total:
                yield pivot, mate, total, admissible
