"""Connected boxes and two separate partitions for sizes 23 through 35."""

import numpy as np
import fan_labels_boxes as box
import descent72 as d
from fan_local import require
from functools import cache


@cache
def profile(m):
    a = np.zeros(4 * m, dtype=int)
    for kind, rows in box.models(m):
        if len(rows) < 24:
            continue
        require(len(rows) == len(set(rows)) and len(set(map(sum, rows))) == 1)
        t = np.array(rows)
        t -= t.min(axis=0)
        t = t[:, np.argsort(t.max(axis=0))]
        x, y, z = t.max(axis=0) + 1
        require(x + y + z < len(a) and len(t) < 1000)
        f = np.zeros((x + 1, y + 1, z + 1), np.int16)
        f[tuple(t.T + 1)] = 1
        f = (
            f.cumsum(axis=0, dtype=np.int16)
            .cumsum(axis=1, dtype=np.int16)
            .cumsum(axis=2, dtype=np.int16)
        )
        i, j = np.triu_indices(x + 1, 2)
        k, end = np.triu_indices(y + 1, 2)
        b, c = np.triu_indices(z + 1, 2)
        # Fix the first interval. Vectorize all choices of the other two.
        for v, w in zip(i, j):
            R = f[w] - f[v]
            r = R[end] - R[k]
            use = np.where(r[:, -1] >= 24)[0]
            if not len(use):
                continue
            r = r[use]
            J = (end - k)[use, None] + w - v + c - b
            V = r[:, c] - r[:, b]
            mask = (V >= 24) & (V > 2 * J - 11)
            np.maximum.at(a, J[mask], V[mask])
    return np.maximum.accumulate(a)


@cache
def bound(m):
    require(23 <= m <= 35)
    b = d.pb.base
    v = b.ordinary(m) // 6
    r = b.lower(b.envelope(m, m), v)
    A = np.zeros((v + 1, len(d.B.prices)), dtype=np.int64)
    a = np.zeros(4 * m, dtype=np.int64)
    for i in range(23, m + 1):
        x = profile(i)
        a[: len(x)] = np.maximum(a[: len(x)], x)
    a = np.maximum.accumulate(a)
    for i in range(24, v + 1):
        h = max(r[i], int(np.searchsorted(a, i)))
        if h < len(a):
            y = 96 * i - 672 - 4 * (h - 9) * np.array(d.B.prices)
            A[i] = np.maximum(A[i], y)
        if i >= 48:
            A[i] = np.maximum(A[i], (A[24 : i - 23] + A[i - 24 : 23 : -1]).max(axis=0))
    B = np.zeros_like(A)
    for i in range(24, v + 1):
        w = i + r[i] + 3
        if w <= v:
            B[w] = np.maximum(B[w], A[i])
    for i in range(44, v + 1):
        B[i] = np.maximum(B[i], B[i - 1])
        if i >= 88:
            B[i] = np.maximum(B[i], (B[44 : i - 43] + B[i - 44 : 43 : -1]).max(axis=0))
    if m % 2 == 0:
        B = np.maximum(B, d.B.pair(m // 2) + d.B.circle(m // 2))
    return tuple(map(int, B[-1]))
