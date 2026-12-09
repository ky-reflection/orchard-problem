"""Enumerate crossings up to the axis of a reflected falling-slope sector."""

from itertools import combinations


def half_sector(entering, leaving, image, axis_pair, triples, sleep_sets=True):
    """Yield all complete triple sets of a reflection-invariant sector."""
    if tuple(image[p] for p in reversed(entering)) != leaving:
        raise ValueError("Reflection must exchange the endpoints of the sector")
    if sorted(p for p, q in enumerate(image) if p == q) != list(axis_pair):
        raise ValueError("The two points on the axis must be the only fixed points")
    count = len(entering)
    target = {point: rank for rank, point in enumerate(leaving)}
    pairs = tuple(combinations(range(count), 2))
    edge_bit = {edge: 1 << i for i, edge in enumerate(pairs)}

    def reflected(event):
        return tuple(sorted(image[p] for p in event))

    events = [edge for edge in pairs if edge != axis_pair and reflected(edge) != edge]
    events.extend(t for t in sorted(triples) if reflected(t) in triples)
    support = [sum(1 << p for p in event) for event in events]
    used = [sum(edge_bit[e] for e in combinations(event, 2)) for event in events]
    reserved = [sum(edge_bit[e] for e in combinations(reflected(event), 2)) for event in events]
    index = {event: i for i, event in enumerate(events)}
    commute = [sum(1 << j for j, other in enumerate(support) if not points & other)
               for points in support]
    completions = set()
    middle = count // 2 - 1

    def search(order, ordinary, chosen, blocked, asleep):
        if ordinary == 5 and len(chosen) == 10:
            if (tuple(sorted(order[middle:middle + 2])) == axis_pair and
                    all(a == image[b] for a, b in zip(order[:middle], reversed(order[middle + 2:])))):
                full = tuple(sorted((*chosen, *(reflected(triple) for triple in chosen))))
                if full not in completions:
                    completions.add(full)
                    yield full
            return
        for left, (a, b) in enumerate(zip(order, order[1:])):
            if target[a] < target[b]:
                continue
            options = []
            if ordinary < 5:
                options.append((tuple(sorted((a, b))), (b, a)))
            if len(chosen) < 10 and left + 2 < count and target[b] > target[c := order[left + 2]]:
                options.append((tuple(sorted((a, b, c))), (c, b, a)))
            for event, reversed_block in options:
                i = index.get(event)
                if i is None or blocked & used[i] or asleep & (1 << i):
                    continue
                length = len(event)
                flipped = order[:left] + reversed_block + order[left + length:]
                yield from search(flipped, ordinary + (length == 2),
                                  (*chosen, event) if length == 3 else chosen,
                                  blocked | reserved[i], asleep & commute[i])
                # Later branches can omit this event until a crossing uses one of its points.
                if sleep_sets:
                    asleep |= 1 << i

    yield from search(entering, 0, (), edge_bit[axis_pair], 0)
