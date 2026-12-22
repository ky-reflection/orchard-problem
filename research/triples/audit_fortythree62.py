"""Reverse interval, deletion and partition checks at 43 of 62."""

from itertools import combinations
from math import isqrt

import chords61
import outer64
from audit_120 import check


def windows():
    for x in range(8, 40):
        y = 43 - x
        for t in range((2 * x + y - 3) // 2 + 1):
            domain = [
                (i, t - i - j, j)
                for j in range(1, y - 1)
                for i in range(1, x - 1)
                if i + 3 <= t - i - j < x - 1
            ]
            for box, j in outer64.corners(domain, 100):
                v = len(box)
                check(6 * v - 13 * j + 111 <= 358)
                check(12 * v - 27 * j + 231 <= 701)
                for k, a in enumerate((125, 128, 132, 136), 40):
                    check(v < a or j >= k)
    print("PASS peeled two paths", flush=True)


def deletion():
    for t in range(62, 68):
        chords61.survive(
            42,
            [
                (i, j, t - i - j)
                for i, j in combinations(range(42), 2)
                if j < t - i - j < 42
            ],
            60,
        )
    for N in range(21, 28):
        for t in range(2):
            rows = [
                (i, j, N + u)
                for u in range(42 - N)
                for i in range(N)
                if i < (j := (t - i - u) % N)
            ]
            chords61.survive(42, rows, 60)
    print("PASS common point ceiling", flush=True)


def partitions():
    for p in (26, 27):

        def price(v):
            width = max(18 if v == 21 else 0, isqrt(12 * v - 4) + 1)
            if v >= 125:
                width = max(width, 40 + (v >= 128) + (v >= 132) + (v >= 136))
            return 12 * v - 84 - p * (width - 9)

        limit = 716 if p == 26 else 701
        for v in range(21, 136):
            check(price(v) + price(21) + 72 <= limit)
        best = {(0, 0): 0}
        for used in range(175):
            for count in range(4):
                if (used, count) not in best:
                    continue
                value = best[used, count]
                if count == 3 or count == 2 and used <= 153:
                    check(value + 72 <= limit)
                for v in range(21, min(154, 175 - used)):
                    key = used + v, min(count + 1, 3)
                    best[key] = max(best.get(key, -10000), value + price(v))
    print("PASS forward piece partitions", flush=True)


if __name__ == "__main__":
    partitions()
    deletion()
    windows()
