# Large cubics at sizes 64 through 71

For an integral real cubic let $m$ count all its smooth originals
and let $k=n-m$. Under the angular and group hypotheses the following first values of $m$ suffice for
$t_3\le\lfloor n(n-3)/6\rfloor+1$, including every larger $m$.
The cubic need not maximize the count.

| $n$ | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 |
|---|---|---|---|---|---|---|---|---|
| First $m$ | 51 | 53 | 53 | 55 | 54 | 57 | 56 | 58 |

## At most two other originals

For $k=0$ use the [all-smooth bound](cubic.md). For $k=1,2$
the following short argument works throughout $m\ge62$.

Assume a violation and write $A$ for the smooth originals.
The [rectangle argument](uniform.md#a-direct-injection) gives
$$
 D=\sum_{x\in A} d_x\le m(k+3)+2k-8\le5m-4<6(m-6)
$$
and $l(m-l)\le D$ for any translation loss $l$.
Thus $l\le5$ or $l\ge m-5$. The low translations form a finite
subgroup by symmetry, subadditivity and $10<m-5$.
Choose $x$ with $d_x\le4$. For any smooth original $z$ outside
the coset through $x$, the difference has loss at most $4+d_z$.
Hence $d_z\ge m-9$ and the internal defect degree of $z$ is at
least $m-12$. There are at most two such outliers since
$3(m-12)>2(n-4)$.

Let $s$ count these outliers, $u=m-s\ge60$ and $\ell=k+s\le4$.
The coset is closed under completion since otherwise its
retained points alone cost $u(u-s)>D$ failures. Write $r$ for the
number of holes. Every subgroup translation loses at most five
retained points, so averaging gives $ur/(u+r)\le5$ and $r\le5$.
The [deletion and reinsertion count](uniform.md#reinsertion)
with all $\ell$ insertions allowed as exterior points gives
$$
 6(F(n)-t_3)\ge2\ell(u-\ell-18)-4+r(u-r-6\ell-12)>0 .
$$
Both terms are positive when $r>0$ and the first always is.
This proof does not require $m\ge70$.

## At least three other originals

For the 87 pairs in the table with $k\ge3$, use the
[angular calculation](fibres-75.md) with $M=2c+6$, $H=m-6$.
Use $(3R,b)=(90,23)$ except at the following five pairs.

| $(n,m)$ | $(3R,b)$ |
|---|---|
| $(64,52),(66,53)$ | $(87,22)$ |
| $(71,58)$ | $(104,24)$ |
| $(64,51)$ | $(84,21)$ |
| $(68,54)$ | $(91,23)$ |

In the final two rows use the [marked tangent estimate and endpoint
matching test](oval68.md#matching-at-an-endpoint). The unmarked
spectral calculation below suffices for the other rows.

Here $u=m-y\ge50$ after the smooth outlier step. This is
sufficient for the [grid argument](pencil-grid.md#a-finite-closed-grid)
with $t=5$ since $3t\le u$.
The same estimate $5B\le k(h+87)$ therefore holds.
For clarity, the failure upper bound at a fixed $B$ is
$$
 D_U\le u+B+\min\left(2f-\epsilon\ell,\,
 2f-2y(u-\ell),\,2(B-b_0)\right),\qquad
 b_0=\ell(u-\ell+1)-f,\quad \ell=k+y .
$$
The last entry follows by deducting both orders of the forced
defective cross pairs. The cleared comparison to $R$ is concave
in $B$ on each side of the split in this minimum. It suffices
to check $b_0$, the upper endpoint $k(u-[u\text{ odd}])$ and the
split clipped to that interval.

The [local calculation](deep_cut_64.py) uses the same initial
arc, midpoint and common-partner tests as the angular calculation.
When the common label is an endpoint, let $A,B$ be the sizes of
that endpoint and the other endpoint, $t$ the larger pivot failure
upper bound and $s$ the omissions. We need only test
$A\ge m-t-2s$, and every row of the other endpoint costs at least
$\pi(\max(0,m-A-2s-c))$ in full degree. The optional test clearing
the allowance of $s$ outside partners is used only when $B\ge s+t$
and the same order-three norm test succeeds. The total-failure and
cross-degree inequalities then suffice. No endpoint requires the
additional stabilizer calculation. All interior cases also fail
before any exceptional nonclosed-grid argument.

Run `python -B triples/deep_cut_64.py`.
It checks 288 reinsertion counts, 522 spectral endpoints, 8,612
levels, 1,154 surviving arcs, 499 endpoint counts and 1,006 interior
counts.
These local calculations depend on the stated geometric and group hypotheses.
