"""Local algebra and indices used in the conditional orchard proof.

No enumeration of configurations, orders or arrangements. Index triples
describe one triangular grid, not a proof that a given real star is a grid.
Only radius-two neighbourhoods, the minimum seed and translated steps
are used. Call from any directory with a standard Python interpreter.
"""
from itertools import permutations, product
from math import comb
from collections import Counter

if not __debug__:
    raise RuntimeError('Do not disable assertions')
out = Counter()


def row(i, j, k):
    """p_i, q_{-j}, r_k. Indices in the other orientation are reflected."""
    assert i - j + k == 0
    return {('p', i), ('q', -j), ('r', k)}


def complete(known, target, base, mid, length, outside):
    """Square of three consecutive labels per family. Any 8 ⇒ the 9th.

    base and mid are the indices of the middle p and (unsigned) q.
    The seven specified triple intersections are the centre and hexagon.
    """
    I, J, K = (range(t-1, t+2) for t in (base, mid, mid-base))
    labels = {('p', i) for i in I} | {('q', -j) for j in J} | {('r', k) for k in K}
    assert len(labels) == 9
    required = [(i, j, k) for i, j, k in product(I, J, K) if i-j+k == 0]
    assert len(required) == 7 and (base, mid, mid-base) in required
    degree = Counter()
    for i, j, k in required:
        assert 1 <= j <= length and 1 <= k <= length
        assert abs(i) <= 1 or (i, j, k) in outside
        degree.update(row(i, j, k))
    assert sorted(degree.values()) == [2]*6 + [3]*3
    assert target in labels and labels - {target} <= known
    known.add(target)
    out['hexagons'] += 1


def outer(edge, sign):
    """Two exterior vertices on one outer line, over edge b to b+1."""
    assert sign in (-1, 1)
    return ({(2, j, j-2) for j in (edge+1, edge+2)} if sign == 1 else
            {(-2, k-2, k) for k in (edge+1, edge+2)})


def central(t):
    return {('p', i) for i in (-1, 0, 1)} | {('q', -j) for j in range(1, t+1)} | \
        {('r', k) for k in range(1, t+1)}


def extension(t, sign):
    # t=4 in the seed, t=5 for every later step after translating both
    # column indices. Do not assume the success of any previous outer row.
    known = central(t)
    outside = outer(t-2, sign) | outer(t-1, sign)
    assert len(outside) == 3
    if sign == 1:
        complete(known, ('p', 2), 1, t-1, t+1, outside)
        complete(known, ('q', -t-1), 1, t, t+1, outside)
        complete(known, ('r', t+1), 0, t, t+1, outside)
    else:
        complete(known, ('p', -2), -1, t-2, t+1, outside)
        complete(known, ('r', t+1), -1, t-1, t+1, outside)
        complete(known, ('q', -t-1), 0, t, t+1, outside)
    assert central(t+1) <= known


def seeds():
    outside = outer(2, 1)
    known = central(3) - {('r', 3)} | {('p', 2)}
    assert len(known) == 9
    complete(known, ('r', 3), 0, 2, 4, outside)
    complete(known, ('q', -4), 1, 3, 4, outside)
    complete(known, ('r', 4), 0, 3, 4, outside)
    assert central(4) <= known
    extension(4, 1)
    for sign in (1, -1):
        extension(5, sign)
        # One outer row with just one G apex, on the interior edge 2--3.
        complete(central(4), ('p', 2*sign), sign, 3 if sign == 1 else 2,
                 4, outer(2, sign))
    # Four distinct intersections of r_3 with the seed rows in columns 2..5.
    assert [3+i for i in range(-1, 3)] == [2, 3, 4, 5]
    assert (2, 5, 3) in outer(3, 1)
    for i in (-1, 1, 2):
        for excluded in range(1, 6):
            pairs = [(j, j-i) for j in range(1, 6) if 1 <= j-i <= 5]
            assert any(excluded not in pair for pair in pairs)
            out['avoiding pairs'] += 1


def crossing():
    # All three local coordinates are now signed. Choose any deep pivot A,
    # transverse pivot B, and either orientation of B's interior edge.
    for a, b, c in permutations('pqr'):
        for d in (-1, 1):
            honey = {(x, t) for x in (a, b, c) for t in (-1, 0, 1)}
            def vertex(i, j, k):
                assert i+j+k == 0
                return {(a, i), (b, j), (c, k)}
            origin = vertex(0, 0, 0)
            edge = vertex(d, 0, -d)
            apex = vertex(0, d, -d)
            second = vertex(0, 2*d, -2*d)
            assert origin | edge | apex <= honey
            assert origin & edge == {(b, 0)} and origin & apex == {(a, 0)}
            assert apex & edge == {(c, -d)}
            # The outer B row at the good apex is the second B partner on A.
            assert (b, 2*d) in second and (b, 2*d) not in honey
            assert len(honey | {(b, 2*d)}) == 10
            out['orientations of the tenth point'] += 1


def grid():
    # Check the finite arithmetic in mesh.md including endpoints. There is no
    # claim that the projection theorem follows from the following tests.
    for a in range(42, 161):
        cap = 7*a-36
        assert 8*(a-8) > cap and 14 < a-7
        assert 9*(a-13) >= cap
        for s in range(9):
            assert (a-s)*(a-2*s) > cap
            if s >= 4:
                assert 2*s*(a-2*s) >= cap
                continue
            u = a-s
            assert u >= 39 and 9*u > 7*(u+9)
            for r in range(9):
                bad = comb(r, 2)+4*r
                for v in (u, u+1):
                    excess = max(0, 4*(v-bad-6-5*r)-6)
                    assert excess == max(0, 4*v-30-36*r-2*r*(r-1))
                assert 2*u-2-r > 4
                out['grid bounds'] += 1
        Q = min(r*(a-r-12)+max(0, 4*a-30-36*r-2*r*(r-1)) for r in range(9))
        if a >= 58:
            assert Q == 4*a-30
        if a in (44, 56):
            assert Q == {44:112, 56:186}[a]
    for N in range(20, 169):
        # Twice the folded coordinates are 1,3,... or 2,4,..., with both
        # fixed orbits omitted. Alternating signs on three successive entries
        # allow only the midpoint. A piece of length four would need two.
        for start in (1, 2):
            folded = list(range(start, N, 2))
            possible = set()
            for x, y, z in zip(folded, folded[1:], folded[2:]):
                assert (x+2*y+z) == 4*y
                if (x+2*y+z) % (2*N) == 0:
                    assert 2*y == N
                    possible.add(y)
            assert len(possible) <= 1
            assert not possible & {folded[1], folded[-2]}
            out['folded grids'] += 1


if __name__ == '__main__':
    seeds()
    crossing()
    grid()
    print('PASS local index and finite arithmetic tests', dict(out))
    print('Geometric realisability, distinctness, projection and the cubic '
          'completion theorem remain mathematical inputs.')
