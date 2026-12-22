"""Reverse order and explicit cuts for the two pair-weight tables."""

import csv
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb

import audit_arc65
import audit_chains64
import audit_middle60
import fan_labels_dense_audit as dense
import lists60
import middle60
import oval_ends
import splits60
from audit_120 import check


def longest(entries, both, end=41):
    # Grow chains from their final triple. Keep a map of available
    # cost-two and cost-three slots, without the forward state tables.
    answer = 0
    suffix = {}
    for x, y, z, w in sorted(entries, reverse=True):
        now = {(3, 6): w} if not both or z > end else {}
        for (a, b, c), states in suffix.items():
            if min(a - x, y - b, c - z) <= 0:
                continue
            for (p, q), value in states.items():
                i = p - int(both and y - b == 2)
                j = q - int(both and y - b == 3)
                if min(i, j) >= 0:
                    now[i, j] = max(now.get((i, j), 0), value + w)
        suffix[x, y, z] = now
        if now and (not both or x < 0):
            answer = max(answer, max(now.values()))
    return answer


def ranks():
    counts = Counter(sum(row) for row in combinations(range(42), 3))
    for t in range(56, 62):
        for q in range(min(dense.lower_order(60, m, 42) for m in range(42, 49)), 124 - t):
            audit_chains64.finite(q, 42, t)
    total = 0
    with lists60.TABLE.open(encoding="ascii") as stream:
        for record in csv.DictReader(stream):
            t = int(record["sum"])
            charges = dict(tuple(map(int, z.split("="))) for z in record["charges"].split())
            links = [[], []]
            tangents = 0
            for i, j in combinations(range(42), 2):
                k = t - i - j
                tangents += k in (i, j)
                if k > 41:
                    links[0].append((i, j, k - 41))
                if k < 0:
                    links[1].append((41 - j, 41 - i, -k))
            bill = {}
            for h, pair in enumerate([(side, *edge) for side in range(2)
                                      for edge in sorted(links[side])]):
                bill[pair] = 10000 - charges.get(h, 0)
            for g in map(int, record["widths"].split()):
                arcs = [[], []]
                joined = []
                smooth = Counter()
                for (side, i, j, b), weight in bill.items():
                    k = 3 * (b - g) - 2
                    arcs[side].append((*sorted((3 * i, 3 * j, k)), weight))
                    positions = (i, j, 41 + b)
                    if side:
                        positions = tuple(41 - v for v in positions[::-1])
                    smooth[positions[0] if side else positions[2]] += weight
                    if b <= g:
                        joined.append((*positions, weight))
                spare = max(smooth.values())
                for a, b in combinations(smooth, 2):
                    if abs(a - b) > 123 - t:
                        spare = max(spare, smooth[a] + smooth[b])
                cost = max(spare, sum(longest(row, False) for row in arcs),
                           longest(joined, True), 10000 * ((165 - 2 * t) // 5))
                cost = 18 * cost + sum(charges.values())
                need = max(816 - 3 * counts[t], 419 - counts[t])
                check(cost == lists60.upper(t, g, charges))
                check(cost < 10000 * (need - tangents))
                total += 1
    check(total == 147)
    print("PASS reversed rank prices", total, flush=True)


@cache
def travel(N, q):
    gaps = audit_middle60.gap_lists(N, q)
    check(gaps == set(oval_ends.gaps(N, q)))
    return gaps


@cache
def ends(N, x, p, q, d):
    answer = set()
    for span, length, jump in travel(N, q):
        if N - span <= max(2 * p, 3 * p - 6):
            continue
        for start in range(-jump, N - x):
            last = start + span
            if last < 0 or last >= N - x + jump:
                continue
            if (start < 0) + (last >= N - x) != d:
                continue
            if (length == N if d == 2 else length + 2 - d <= N):
                answer.add((start, last))
    check(answer == splits60.ends(N, x, p, q, d))
    return answer


@cache
def viable(N, x, p, lo, hi):
    for_q = []
    for r, q, d in middle60.options(N, x, 1):
        if r != p or q <= d:
            continue
        if q == 1:
            if max(x, lo) <= min(hi, N - 1):
                for_q.append((q, d))
        elif any(lo <= x + a and x + b <= hi for a, b in ends(N, x, p, q, d)):
            for_q.append((q, d))
    return for_q


def splits():
    groups = defaultdict(list)
    with splits60.TABLE.open(encoding="ascii") as stream:
        for row in list(csv.reader(stream))[1:]:
            N, h, t, tau, base, unit, pay, oval, mixed = map(int, row[:-1])
            x = 42 - N
            fees = dict(tuple(map(int, z.split("="))) for z in row[-1].split())
            check(0 <= oval <= unit and pay >= unit * (x // 2))
            for p, q, d in middle60.options(N, x, 1):
                if q > d + N - x - h or (p > base and q > d):
                    continue
                if p and q > d and q >= 2 and not ends(N, x, p, q, d):
                    continue
                check(unit * p + (unit - oval) * q <= pay + mixed * d)
            T = (N * x - tau) // 2
            goal = max(816 - 3 * T, 419 - T)
            amount = (18 - h) * pay + mixed * tau + oval * (comb(N, 2) - T + tau)
            check(amount + sum(fees.values()) + h * (N // 2) * (unit - oval) < goal * unit)
            groups[N, t, base].append((h, unit, pay, oval, mixed, fees))
    count = 0
    for (N, t, base), bills in groups.items():
        x = 42 - N
        indices = {p: i for i, p in enumerate(combinations(range(x), 2))}
        seen = set()
        for cut in range(x, N):
            for path in audit_arc65.paths(N, x, t, cut, base):
                lifts = [cut - N + (t - i - j - cut) % N for i, j in path]
                lo = max(max(lifts), max(j for i, j in path)) + 1
                hi = min(min(lifts) + 1, min(i for i, j in path)) + N - 1
                if (path, lo, hi) in seen:
                    continue
                seen.add((path, lo, hi))
                for q, d in viable(N, x, len(path), lo, hi):
                    for h, unit, pay, oval, mixed, fees in bills:
                        if q - d <= N - x - h:
                            total = sum(unit - fees.get(indices[e], 0) for e in path)
                            check(total + (unit - oval) * q <= pay + d * mixed)
        count += len(seen)
    check(len(groups) == sum(range(23, 28)))
    print("PASS explicit cuts, independent endpoints", count, flush=True)


if __name__ == "__main__":
    ranks()
    splits()
