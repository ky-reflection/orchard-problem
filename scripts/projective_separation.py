#!/usr/bin/env python3
"""Regenerate the seven-point projective separation certificate.

The witness search uses the monotone quadruple test to find a small
initial collection of signed edge sets. The actual proof tree uses a
weaker hypothesis. At each ordered triple of the six finite points it
excludes one of the two alternating sign patterns, and checks *both*
possibilities. No enumeration of point configurations is needed.

Run without arguments to verify the committed Lean table. Use --write
to regenerate it. Only the Python standard library is required.
"""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "Orchard" / "SeparationData.lean"
TRIPLES = sorted(combinations(range(6), 3), key=lambda t: t[::-1])
PACKETS = [tuple(TRIPLES.index(t) for t in combinations(q, 3))
           for q in combinations(range(6), 4)]
FULL = (1 << 64) - 1
Edge = tuple[int, int, int]


def patterns() -> list[int]:
    """Heuristics for witness discovery only. The Lean proof discards these tests."""
    states = [0]
    for i in range(20):
        checks = [q for q in PACKETS if q[-1] == i]
        states = [v for state in states for v in (state, state | 1 << i)
                  if all(sum(((v >> j) ^ (v >> k)) & 1
                             for j, k in zip(q, q[1:])) <= 1 for q in checks)]
    return states


def allowed(t: tuple[int, int, int], b: int) -> int:
    i, j, k = t
    return sum(1 << x for x in range(64)
               if ((x >> i) & 1) == b or ((x >> j) & 1) != b or ((x >> k) & 1) == b)


MASKS = [(allowed(t, 0), allowed(t, 1)) for t in TRIPLES]


def column(x: int, i: int) -> int:
    return ((x | 64) >> i) & 1


def cost(x: int, edges: list[Edge]) -> int:
    return sum(column(x, i) ^ column(x, j) ^ s for i, j, s in edges)


def coverage(edges: list[Edge]) -> int:
    return sum(1 << x for x in range(64) if 8 * cost(x, edges) <= 3 * len(edges))


def cycles(cuts: list[int], mask: int):
    sides = sorted({(x | 64) & mask for x in cuts} | {~(x | 64) & mask for x in cuts})
    for x in sides:
        vertices = [i for i in range(7) if mask >> i & 1 and x ^ (1 << i) in sides]
        if len(vertices) != mask.bit_count():
            continue
        edges = [(i, j, ((x >> i) ^ (x >> j)) & 1) for i, j in combinations(vertices, 2)
                 if x ^ (1 << i | 1 << j) in sides]
        if len(edges) == len(vertices) and all(cost(y, edges) <= 2 for y in cuts):
            yield edges


def bits(x: int, edges: list[tuple[int, int]]) -> int:
    return sum((column(x, i) ^ column(x, j)) << k for k, (i, j) in enumerate(edges))


def signed(edges: list[tuple[int, int]], flips: int) -> list[Edge]:
    return [(i, j, (flips >> k) & 1) for k, (i, j) in enumerate(edges)]


def witness(cuts: list[int]) -> list[Edge]:
    # First try a hexagon. Then try a pentagon and a triangle with one
    # shared vertex. Either component may carry the odd number of flips.
    for omit in range(7):
        for edges in cycles(cuts, 127 ^ (1 << omit)):
            return edges
    for a, b in combinations(range(7), 2):
        for edges in cycles(cuts, 127 ^ (1 << a | 1 << b)):
            for c in range(7):
                if c in (a, b):
                    continue
                for i, j in ((0, 0), (0, 1), (1, 0), (1, 1)):
                    trial = edges + [(a, c, i), (b, c, j), (a, b, 1 ^ i ^ j)]
                    if all(cost(x, trial) <= 3 for x in cuts):
                        return trial
    for a, b in combinations(range(7), 2):
        for c in range(7):
            if c in (a, b):
                continue
            triangle = [(a, c), (b, c), (a, b)]
            tri = [bits(x, triangle) for x in cuts]
            for t in permutations(i for i in range(7) if i not in (a, b, c)):
                if t[0] > t[-1]:
                    continue
                vertices = (c, *t, c)
                pentagon = list(zip(vertices, vertices[1:]))
                vals = [bits(x, pentagon) for x in cuts]
                for s in range(32):
                    if s.bit_count() % 2 == 0 or (31 ^ s) in vals:
                        continue
                    need = {j for i, j in zip(vals, tri) if (i ^ s).bit_count() == 3}
                    if len(need) == 1:
                        return signed(pentagon, s) + signed(triangle, next(iter(need)))
    raise ValueError("No signed edge witness found")


def candidates() -> dict[int, list[Edge]]:
    result = {}
    initial = patterns()
    for v in initial:
        mask = FULL
        for j, pair in enumerate(MASKS):
            mask &= pair[v >> j & 1]
        cuts = [x for x in range(64) if mask >> x & 1]
        edges = witness(cuts)
        covered = coverage(edges)
        if mask & covered != mask:
            raise ValueError("Witness failed on its input")
        result[covered] = edges
    print(f"{len(initial)} witness seeds, {len(result)} different coverage masks")
    return result


def build(witnesses: dict[int, list[Edge]]) -> tuple[list[int], int]:
    rows = []

    @lru_cache(None)
    def gap(mask: int) -> int:
        return min((mask ^ (mask & covered)).bit_count() for covered in witnesses)

    def priority(a: int, b: int):
        return max((a.bit_count() - 18) * gap(a), (b.bit_count() - 18) * gap(b)), gap(a) + gap(b)

    def visit(mask: int) -> int:
        for covered, edges in witnesses.items():
            if mask & covered == mask:
                code = sum((i | j << 3 | s << 6) << (7*k)
                           for k, (i, j, s) in enumerate(edges))
                rows.append((code << 2) | (1 if len(edges) == 6 else 2))
                return 1
        _, t, left, right = min((priority(mask & a, mask & b), t, mask & a, mask & b)
                                for t, (a, b) in enumerate(MASKS)
                                if mask & a != mask and mask & b != mask)
        i, j, k = TRIPLES[t]
        pos = len(rows)
        rows.append(0)
        dl = visit(left)
        rows[pos] = (i | j << 3 | k << 6 | len(rows) << 9) << 2
        dr = visit(right)
        return 1 + max(dl, dr)

    depth = visit(FULL)
    counts = Counter(r & 3 for r in rows)
    print(f"{counts[0]} branches, {counts[1]} six-edge leaves, {counts[2]} eight-edge leaves, "
          f"depth {depth}")
    return rows, depth


def replay(rows: list[int], depth: int):
    """Independently inspect every encoded node and every surviving cut."""
    seen = set()

    def visit(i: int, cuts: list[int], fuel: int):
        if fuel == 0 or i in seen:
            raise ValueError("Invalid child")
        seen.add(i)
        word = rows[i]
        if not 0 <= word < 1 << 64:
            raise ValueError("Word overflow")
        r = word >> 2
        if word & 3 == 0:
            a, b, c = r & 7, (r >> 3) & 7, (r >> 6) & 7
            if not a < b < c < 6:
                raise ValueError("Invalid triple")
            for v, child in enumerate((i+1, r >> 9)):
                sub = [x for x in cuts if (column(x, a), column(x, b), column(x, c))
                       != (1-v, v, 1-v)]
                visit(child, sub, fuel-1)
            return
        n = 6 if word & 3 == 1 else 8
        edges = [((r >> (7*j)) & 7, (r >> (7*j+3)) & 7, (r >> (7*j+6)) & 1)
                 for j in range(n)]
        if any(a == b or max(a, b) >= 7 for a, b, _ in edges):
            raise ValueError("Bad edge")
        if any(8 * cost(x, edges) > 3 * n for x in cuts):
            raise ValueError("Incorrect leaf")

    visit(0, list(range(64)), depth)
    if len(seen) != len(rows):
        raise ValueError("Unreachable rows")


def lean(rows: list[int], depth: int) -> str:
    pages = [sum(w << (64*i) for i, w in enumerate(rows[start:start+32]))
             for start in range(0, len(rows), 32)]

    def pick(a: int, b: int, d: int) -> str:
        if a + 1 == b:
            return hex(pages[a])
        k = (a+b)//2
        pad = "  " * d
        return (f"if j < {k} then\n{pad}  {pick(a, k, d+1)}\n{pad}else\n"
                f"{pad}  {pick(k, b, d+1)}")

    # Split the kernel checks into subtrees to bound peak memory.
    proofs = []

    def certify(i: int, end: int, d: int, ok: str):
        if end-i <= 32:
            proof = "⟨by decide +kernel⟩"
        else:
            word = rows[i] >> 2
            k = word >> 9
            certify(i+1, k, d-1, f"(narrow {ok} {word} false)")
            certify(k, end, d-1, f"(narrow {ok} {word} true)")
            proof = f"Good.join {word} (by decide +kernel) chunk{i+1} chunk{k}"
        proofs.append(f"private theorem chunk{i} : Good rows {d} {i}\n    {ok} :=\n  {proof}\n")

    certify(0, len(rows), depth, "(fun _ => true)")
    chunks = "\n".join(proofs)
    return f"""import Orchard.SeparationKernel

/- Generated by scripts/projective_separation.py. The kernel checks
   each branch and all allowed cuts at every leaf. -/

namespace Orchard.Separation

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private def page (j : Nat) : Nat :=
  {pick(0, len(pages), 1)}

def rows (i : Nat) := (page (i/32) >>> (64*(i%32))) % 0x10000000000000000

{chunks}
theorem verified : check rows {depth} 0 (fun _ => true) = true := chunk0.checked

end Orchard.Separation

#print axioms Orchard.Separation.verified
"""


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the Lean table")
    args = parser.parse_args()
    rows, depth = build(candidates())
    replay(rows, depth)
    text = lean(rows, depth)
    if args.write:
        TARGET.write_text(text, encoding="utf-8", newline="\n")
    if TARGET.read_text(encoding="utf-8") != text:
        raise SystemExit("stale certificate in Orchard/SeparationData.lean")
    print("Orchard/SeparationData.lean checked")


if __name__ == "__main__":
    main()
