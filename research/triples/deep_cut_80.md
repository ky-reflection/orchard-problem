# Large cubics at sizes 71 through 95

For a hypothetical violation of $t_3\le\lfloor n(n-3)/6\rfloor+1$,
let $m$ count **all** smooth originals on a specified real integral
cubic. The following is the first excluded value of $m$, so the
largest size left to consider is one less.

| $n$ | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 78 | 79 |
|---|---|---|---|---|---|---|---|---|---|
| $m$ | 59 | 58 | 60 | 59 | 61 | 61 | 63 | 62 | 64 |
| $n$ | 80 | 81 | 82 | 83 | 84 | 85 | 86 | 87 | 88 |
| $m$ | 64 | 66 | 65 | 67 | 67 | 68 | 68 | 70 | 69 |
| $n$ | 89 | 90 | 91 | 92 | 93 | 94 | 95 |  |  |
| $m$ | 71 | 71 | 73 | 72 | 74 | 74 | 76 |  |  |

Write $k=n-m$. Use the [all-smooth proof](cubic.md) at $k=0$ and
the [quarter theorem](quarter.md) at $k\ge1$ only when **both**
$m\ge70$ and $m\ge4k+14$. There are 145 remaining size pairs
above or at the listed thresholds, including 67 with $m<70$ and
$m\ge4k+14$.

For these pairs apply the [angular fibre argument](deep_cut_96.md)
with exactly the same arithmetic tests. The lower size $74$ for
$|U|$ in its first geometric input can be replaced here by $57$.
Indeed $|U|=m-y$ with $y\le1$ at that stage, so every finite
closed grid then has $h\ge57$. The
[projection bound](pencil-grid.md#a-finite-closed-grid) applies
at both $t=5,6$ since $3t\le h$. There are no surviving interior
counts requiring the separate nonclosed-grid assertion.

The [first calculation](deep_cut_80.py) uses the same region test
on the enlarged domain. It checks 51,181 parameter layers, leaving
1,818 distinct angular cases with 486 endpoint and 433 interior
counts. The [second calculation](deep_cut_80_audit.py) uses the
independent scan with explicit heavy counts and both endpoint
orders. It checks 61,874 heavy counts and 228,400 pivot choices.
Each calculation leaves 268 size pairs to the quarter theorem.

Run `python -B triples/deep_cut_80.py` and
`python -B triples/deep_cut_80_audit.py`. These checks address the
large-cubic alternative only.
