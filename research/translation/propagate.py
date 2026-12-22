"""Sparse certificates for the two propagation rules in GLUING.md.

The propagator sees opaque point IDs and an exact third-point oracle.
The cyclic labels are used only by the fixture and final independent check.
"""
from math import gcd
from random import Random


def require(ok):
    if not ok:
        raise ValueError("missing or inconsistent incidence certificate")


def grow(points, third, p, u, q0):
    cache = {}
    triples = set()

    def mul(x, y):
        if (x, y) not in cache:
            z = third(x, y)
            require(z in points and len({x, y, z}) == 3)
            triples.add(frozenset((x, y, z)))
            for a, b, c in ((x, y, z), (y, z, x), (z, x, y)):
                require(cache.setdefault((a, b), c) == c)
                require(cache.setdefault((b, a), c) == c)
        return cache[x, y]

    # Five columns, with the outer witness kept outside the initial region.
    t = {0: p, -1: u, 3: q0}
    for i in range(3, 8):
        t[-i] = mul(p, t[i])
        if i < 7:
            t[i + 1] = mul(u, t[-i])
    t[1] = mul(t[3], t[-4])
    require(all(mul(t[1], t[i]) == t[-i-1] for i in range(3, 7)))
    require(len({mul(t[i+2], t[-i]) for i in range(3, 6)}) == 1)
    known = set(t.values())
    require(len(known) == 13)
    steps = {u: p}
    sizes = [len(known)]

    def link(i, j):
        # Transport the step i -> i+1 to j -> j+1 via a known bridge.
        a, b, c, d = (t[k] for k in (i, i+1, j, j+1))
        require({a, b, c, d} <= known and steps[a] == b)
        r = mul(a, d)
        require(r in known and r == mul(b, c))
        require(steps.setdefault(c, d) == d)

    def square(i, j):
        a, b, c, d = (t[k] for k in (i, i+1, j, j+1))
        require({a, b, c, d} <= known and steps[a] == b and steps[c] == d)
        require(a != b and a != c and mul(a, d) == mul(b, c))
        return mul(a, d)

    for i in range(3, 7):
        link(-1, i)
        link(-1, -i-1)
    link(3, 0)
    t[2], t[-2] = square(-7, 4), square(-5, 6)
    known.update((t[2], t[-2]))
    for i in (-3, -2, 1, 2):
        link(3 if i in (-3, 1) else 4, i)
    sizes.append(len(known))

    # Batch using only previously verified arrows, then certify the new edges.
    radius = 7
    while known != points:
        stop = False
        for s in range(radius + 1, 2 * radius - 2):
            j = s - radius
            t[s], t[-s] = square(-radius, -j-1), square(radius-1, j)
            if t[s] == t[-s] or len(t) == len(points):
                stop = True
                break
        known.update(t.values())
        for k in range(radius + 1, s + 1):
            j = k - radius
            link(-j, k-1)
            link(j-1, -k)
        sizes.append(len(known))
        radius = s
        if stop:
            break
    if t[radius] != t[-radius]:
        t[radius + 1] = t[-radius]
        link(1, radius)
    require(set(steps) == known == set(steps.values()))
    inside_cost = len(triples)

    # A cycle supplies a three-arrow path at every vertex. Its anchors
    # remain fixed, even if many disjoint external cycles are absorbed.
    anchors = [t[i] for i in range(-5, 5)]
    pending = points - known
    cycles = 0
    while pending:
        start = x = next(iter(pending))
        path = {}
        while x not in path:
            require(x in pending)
            y = mul(mul(x, anchors[0]), anchors[1])
            require(all(mul(x, a) == mul(y, b)
                        for a, b in zip(anchors, anchors[1:])))
            path[x] = y
            x = y
        require(x == start)
        for x, y in path.items():
            steps[y] = x  # external arrows have the reversed anchor step
        pending.difference_update(path)
        cycles += 1
    return steps, sizes, cycles, inside_cost, len(triples)


def fixture(n, step):
    ids = list(range(n))
    Random(51).shuffle(ids)
    label = {v: i for i, v in enumerate(ids)}

    def third(x, y):
        z = ids[(-label[x] - label[y]) % n]
        return z if len({x, y, z}) == 3 else None

    args = (set(ids), third, ids[0], ids[-step], ids[3*step])
    result, sizes, cycles, inner, total = grow(*args)
    require(sizes[-1] == n // gcd(n, step))
    require(result == {x: ids[(i + step) % n] for i, x in enumerate(ids)})
    print(f"n={n} step={step} sizes={sizes} external_cycles={cycles} "
          f"triples={inner}/{total} checked={len(result)}")
    return args


if __name__ == "__main__":
    fixture(499, 1)
    fixture(500, 1)
    points, third, p, u, q0 = fixture(500, 25)

    # Remove an outer triple. The sparse construction must stop.
    r0 = third(p, q0)
    q2 = third(u, third(p, third(u, r0)))
    removed = {q2, r0, third(q2, r0)}
    try:
        grow(points, lambda x, y: None if {x, y} <= removed else third(x, y), p, u, q0)
    except ValueError:
        print("missing outer witness rejected")
    else:
        raise AssertionError("incomplete certificate accepted")
