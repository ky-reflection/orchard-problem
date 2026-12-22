"""Rebuild or check the small saturated sixteen-wire Lean certificate.

This models only equality in one four-swap sector.  It is independent
of the archived scans of ordered support pairs. The order of the
breadth-first traversal fixes the table indices, not the proof.
Lean checks closure, terminal membership and every branch of the
three-route test with natural-number operations.
"""
from __future__ import annotations

import argparse
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
Word = tuple[int, ...]
COUNT = 11062
ENDS = 942


def successor(g: Word, j: int) -> Word | None:
    """Apply the unique possible move at the boundary of slots j and j+1."""
    k = 2 * j
    a, b, c, d = (x // 2 for x in g[k : k + 4])
    if b >= c:
        return None
    if a < b:
        if d > c or a >= d:
            return None
        width = 3
    elif c < d:
        if a >= d:
            return None
        k += 1
        width = 3
    else:
        if a >= c or b >= d:
            return None
        k += 1
        width = 2
    return g[:k] + g[k : k + width][::-1] + g[k + width :]


def orbit() -> tuple[list[Word], dict[Word, int], list[Word]]:
    states = [tuple(range(16))]
    index = {states[0]: 0}
    ends = []
    for word in states:
        if all(a // 2 < b // 2 for a, b in zip(word[::2], word[1::2])):
            ends.append(word)
        for j in range(7):
            child = successor(word, j)
            if child is not None and child not in index:
                if len(states) >= COUNT:
                    raise ValueError("orbit exceeds certified state count")
                index[child] = len(states)
                states.append(child)
    if len(states) != COUNT or len(ends) != ENDS:
        raise ValueError("orbit size changed")
    return states, index, ends


def packed(values, width: int) -> int:
    out = 0
    for i, x in enumerate(values):
        if x < 0 or x.bit_length() > width:
            raise ValueError("value does not fit table field")
        out |= x << (i * width)
    return out


def rows(states: list[Word], index: dict[Word, int], ends: list[Word]) -> list[int]:
    terminals = {word: i for i, word in enumerate(ends)}
    data = []
    for word in states:
        links = (index.get(successor(word, j), 0) for j in range(7))
        data.append(packed(word, 4) | (packed(links, 14) << 64) |
                    (terminals.get(word, 0) << 162))
    return data


def masks(ends: list[Word]) -> list[list[int]]:
    # Include the final flip on the way into the next sector.
    a = [[0] * 16 for _ in range(16)]
    for r, g in enumerate(ends):
        for i in range(16):
            a[i][g[i ^ 1]] |= 1 << r
    return a


def tree(mask: list[list[int]]) -> tuple[int, list[int]]:
    """Emit the splitting index at each node, in the checker's preorder."""
    full = (1 << ENDS) - 1
    tape = []

    def split(p: int, q: int, r: int) -> int:
        choice = None
        for i in range(16):
            right = [(k, r & mask[i][k]) for k in reversed(range(16)) if r & mask[i][k]]
            left = [(j, p & mask[j][15-i]) for j in reversed(range(16)) if p & mask[j][15-i]]
            children = [(u, mask[k][j] & q, v) for k, v in right for j, u in left
                        if mask[k][j] & q]
            if children == [(p, q, r)]:
                continue
            rank = (len(children), sum(a.bit_count() * b.bit_count() * c.bit_count()
                                       for a, b, c in children))
            if choice is None or rank < choice[0]:
                choice = rank, i, children
            if not children:
                break
        if choice is None:
            raise ValueError("three routes compose to reversal")
        _, i, children = choice
        tape.append(i)
        return 1 + max((split(a, b, c) for a, b, c in children), default=0)

    depth = split(full, full, full)
    return depth, tape


def table(name: str, values: list[int], width: int, page: int) -> str:
    pages = [packed(values[i : i+page], width) for i in range(0, len(values), page)]

    def pick(a: int, b: int, depth: int) -> str:
        if b == a + 1:
            return hex(pages[a])
        c = (a + b) // 2
        pad = "  " * depth
        left = pick(a, c, depth + 1)
        right = pick(c, b, depth + 1)
        return f"if j < {c} then\n{pad}  {left}\n{pad}else\n{pad}  {right}"

    return (f"private def {name}Page (j : Nat) : Nat :=\n  {pick(0, len(pages), 1)}\n\n"
            f"def {name} (i : Nat) := ({name}Page (i/{page}) >>> ({width} * (i%{page})))"
            f" % {hex(1 << width)}\n\n")


def chunks(tag: str, predicate: str, count: int, block: int) -> str:
    labels = []
    text = []
    for i in range(0, count, block):
        j = min(i + block, count)
        key = f"{tag}{i}"
        labels.append(key)
        text.append(f"private theorem {key} : Block ({predicate}) {i} {j} :=\n"
                    "  Block.of_check (by decide +kernel)\n")

    def join(keys: list[str]) -> str:
        if len(keys) == 1:
            return keys[0]
        k = len(keys) // 2
        return f"(Block.join {join(keys[:k])}\n    {join(keys[k:])})"

    text.append(f"private theorem {tag}All : Block ({predicate}) 0 {count} :=\n  {join(labels)}\n")
    return "\n".join(text) + "\n"


def header(module: str) -> str:
    return (f"import Orchard.{module}\n\n"
            "/- Generated by scripts/wiring_saturated.py. All packed fields used in the proof\n"
            "   are checked below by kernel reduction. -/\n\n"
            "namespace Orchard.Wiring.Orbit\n\n"
            "set_option maxRecDepth 4096\n"
            "set_option maxHeartbeats 8000000\n\n")


def artifacts() -> dict[str, str]:
    states, index, ends = orbit()
    mask = masks(ends)
    depth, tape = tree(mask)
    print(f"{len(states)} states, {len(ends)} terminals, {len(tape)} splits, depth {depth}")
    result = header("WiringOrbitTree")
    result += table("terms", [packed(g, 4) for g in ends], 64, 32)
    result += table("bits", [x for line in mask for x in line], ENDS, 4)
    result += ("def choices (i j : Nat) := bits (16*i+j)\n\n"
               f"def tape := {hex(packed(tape + [1], 4))}\n\n")
    result += chunks("terminal", "covers terms choices", ENDS, 64)
    result += ("theorem free : Free terms :=\n"
               f"  free_of_check (d := {depth}) (tape := tape) terminalAll (by decide +kernel)\n\n"
               "end Orchard.Wiring.Orbit\n\n#print axioms Orchard.Wiring.Orbit.free\n")

    data = header("WiringOrbitData")
    data += table("rows", rows(states, index, ends), 172, 64)
    data += chunks("row", "checkNode rows terms", COUNT, 96)
    data += ("theorem closed : Closed rows terms := ⟨by decide +kernel,rowAll⟩\n\n"
             "end Orchard.Wiring.Orbit\n\n#print axioms Orchard.Wiring.Orbit.closed\n")
    return {"WiringOrbitData.lean": result, "WiringOrbitRows.lean": data}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the two Lean tables")
    args = parser.parse_args()
    for name, text in artifacts().items():
        path = ROOT / "Orchard" / name
        if args.write:
            path.write_text(text, encoding="utf-8", newline="\n")
        elif path.read_text(encoding="utf-8") != text:
            raise SystemExit(f"stale certificate in Orchard/{name}")
        print(f"Orchard/{name} checked")


if __name__ == "__main__":
    main()
