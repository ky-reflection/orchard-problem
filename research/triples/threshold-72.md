# A conditional descent from 75 to 72

The proposed value is $F(n)=\lfloor n(n-3)/6\rfloor+1$. The new
[scalar certificate](descent72_scalar.csv) and [middle certificate](descent72_middle.csv)
exclude the numerical alternatives for 72, 73 and 74 under the geometric
inputs below. From 75 use [the existing argument](threshold-75.md).
The [Lean numerical entry](orchard_75.lean) still begins at 75.
The [cyclic construction](../../Orchard/Lower.lean) supplies the lower
bound independently.

Suppose $T>F(n)$. At most $f=n-4-2[3\mid n]$ unordered pairs are
outside exact triples. Use all integral cubics with at least twelve
smooth originals. Let $m$ be their largest smooth population, or
zero for an empty family. Singular originals do not enter a row.

| $n$ | No removal | Remove a largest row | Middle | Angular | Quarter | All smooth |
|---:|---:|---:|---:|---:|---:|---:|
| 72 | 0–40 | 41–52 | 53–56 | 57–69 | 70–71 | 72 |
| 73 | 0–37 | 38–50 | 51–58 | 59–69 | 70–72 | 73 |
| 74 | 0–40 | 41–52 | 53–58 | 59–69 | 70–73 | 74 |

The 222 pairs include harmless formal sizes below twelve.
The [angular extension](deep_cut_72.md) meets the [earlier region](deep_cut_80.md)
at 58, 60 and 59 respectively. For $m\ge70$ use the
[quarter argument](quarter.md) when $k=n-m>0$, since $m\ge4k+14$,
and the [smooth argument](cubic.md) for $k=0$.

## Prices on a common family

Use the [curvature prices](polyfan_curve.md), replacing the price at
$P=4p=48$ by the [quadrilateral price](polyfan_peak.md). The additional
column named `flex` uses [the ordinary tangency count](polyfan_flex.md)
with $\lambda=1$ at $p=12$. The required total in original units is
$$H=n(n-1)-65f+200.$$
At $n=72,73,74$ this gives $1022,971,1052$. At a fixed price the
sum runs over the same real cubic family. A row with zero contribution
can be left out of the payment, while its incidence vector is unchanged.
The matrix and the scalar parameter are fixed before choosing a price.

For an individual piece with $v\ge8$ and $j$ chains the ordinary price is
$D_P=6v-(P/4)(j-9)-42$. At $P=48$ write $D=6v-12j+66$.
For the flex column add at most six per curve to the sum of positive
$D$ values. The [small-piece bounds](fan-labels-boxes.md) and
[mark restrictions](polyfan_flex.md#sizes-up-to-25) give the following caps.

| Smooth size | Through 21 | 22 | 23 | 24 | 25 |
|---|---:|---:|---:|---:|---:|
| Flex column | 0 | 3 | 10 | 21 | 30 |
| Sum of positive $D$ | 0 | 0 | 6 | 18 | 30 |

For the second row a positive piece needs $v\ge24$ and $j\ge17$ by
$12v\le j^2+3$. Complete pairs at these sizes have no positive mixed
piece. In the other models at most 35, 40, 46 or 51 cells fit into
one class at sizes 22 through 25. Across classes use the disjoint
expansion $v+\lceil\sqrt{12v-3}\rceil+3$. Three pieces cannot fit,
even in a partition into two classes. The [replay](audit72.py)
enumerates two sizes against the elementary budget $\lfloor m(m-1)/6\rfloor$
and the one-piece bounds. For $P\ge48$ reduce a positive sum by at
least $2(P-48)$ if anything still contributes. Use zero otherwise.
All other ordinary prices follow the [two partitions](threshold-80.md)
with the five label models and the separate two-circle alternative.

## Splitting the primary count

For a smooth subset $P_0$ of size $m$ let $B$ be six times the number
of collinear triples of distinct members, including triples on lines
with further originals. Write $K=n(n-1)+f-3m(n-m)$. Give weight three
to each pair internal to either side of $P_0$. This pays three per
exact triple and six more for each nominal triple inside $P_0$.
Since $3T\ge\binom n2-f$, we have $B\le K$. The all-smooth bound
also gives $B\le m(m-3)+6$ for $m\ge17$ by applying it to $P_0$ alone.

For a second cubic of size $a$ and nominal count $B'$ let the four
parts be $x$ (primary only), $y$ (secondary only), $z$ (both) and
$t$ (neither). Put $i=|z|\le9$. The following weights apply to the
removed ranges here, where $n\le 2m+1$.

| Pair | xx | xy | xz | xt | yy | yz | yt | zz | zt | tt |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Weight | 3 | 0 | 3 | 0 | 3 | 3 | 3 | 5 | 0 | 3 |

Each exact triple is paid three plus six for each set containing it.
On a longer line either cubic contains at most three points. Two
different nominal triples there share at most one pair, so at least
five pairs pay three each. A shared nominal triple has three pairs of
weight five. Summing the weights and subtracting $3T$ gives
$$B+B'\le K+3i(a-i)+i(i-1).$$

In each nominal interval $[u,v]$ in the CSV, $6u\le B\le6v$.
Use $6v$ on the primary and the last inequality with $B\ge6u$
on the other rows, maximizing over feasible $i$. This keeps the two
costs consistent. The six primary sizes requiring splits at $n=73$ occur at
$m=39,41,42,44,46,48$. The other removed sizes need one interval each.

When pricing a row with nominal ceiling $U$, bound its exact internal
triples by $\lfloor U/6\rfloor$. A contributing closed circle of size
$h$ needs $h(h-3)\le U$. The [closed-coset test](path-bounds.md)
also bounds $h$ by $\lfloor(n+3)/2\rfloor$ in these ranges. A complete
pair of grids of size $N$ needs $3N(N-1)\le U$ from the oval pairs,
and a further $N(N-3)$ if a pseudoline triple closes the union.
Keep both prices when this is possible. Otherwise use the
[nonclosed pair test](path-bounds.md#the-complete-pair).

## Checking the continuous parameter

Use the [incidence estimate](threshold-120.md) with parameter $t$ in
the original coordinate. With no removal take $V(t)=n-t^2/9$.
After removal take
$$ V(t)=n-m-\frac{m(t-9)^2}{9(m-9)}.$$
Let $R$ be the required revenue less the primary price, or just the
revenue without removal. For each positive secondary price $c$ at size
$a$, verify $R>0$, $t<a$ and
$$R(a-t)^2>c(a-9)V(t).$$
The CSV uses thousandths for the endpoints. Their union begins at zero
and ends strictly beyond the positive root of $V$. The independent
replay evaluates the quadratic at both endpoints and its clamped
vertex using rational arithmetic. The 54 nominal intervals use 129
slices and 1,896 quadratic comparisons.

## Packing in the middle

Use only the flex column. The [middle table](descent72_middle.csv)
gives the loss $w$ from [the deep cut](deep-cut.md) when used.
The old table covers larger $n$. Here we use its inequalities and
recheck the witnesses at the new sizes. Each nonzero row satisfies
$3k\le m$ and $m-k\ge15$ as required by the
[loss lemma](orchard_deep_cut.lean). The [real cubic input](../../Orchard/DeepReal.lean)
has no lower bound on $n$.
The actual internal budget is at most
$\lfloor\min(m(m-3)+6,K-w)/6\rfloor$. At $m\ge54$ apply the
[ordered segment test](segment.md) at length 54. It excludes all
13 required cases, so a path carrying a single-path class has at most
53 sites. The [dense class bounds](fan-labels-dense.md) then supply
limits on one class, two classes and one piece. Use the [class
calculation](threshold-75.md#the-class-calculation) with the fee
of each part also bounded below by $6v-M$ for the piece limit $M$.
The extra six is charged once after summing. The smaller rows use
the unrestricted ordinary calculation and the same extra six.

Every positive secondary has at least 22 members and at most $k+9$.
With at least two, each has at most $k+5$ by inclusion-exclusion
against the primary and another secondary. If $q$ secondaries have
sizes $a_i$, let $y=\sum(a_i-9)$. Write $\Phi(d,r)$ for the minimum
of $\sum l(l-1)$ when $r$ incidences are distributed among $d$ points.
Balancing the integer multiplicities attains this minimum. At most
$9q$ memberships are on the primary, and $y/k\ge13q/k\ge9q/m$.
Moving incidences toward the primary up to $9q$ can only reduce
the balanced minimum. Thus
$$\Phi(m,9q)+\Phi(k,y)\le9q(q-1).$$
Apply this to every prefix. The generator maximizes payment at each
$q,y$ until no extension survives. The audit uses affine upper bounds
on payment versus size and counts unordered intersections directly.
Failure at $q$ also excludes any larger family by restriction.

The two closest comparisons both occur at size 73. At $m=53$ the sum
is at most $870+96=966$ and at $m=57$ at most $936+30=966$, against
971 required. These five units are a margin in the accounting inequality.

## Reproduction and scope

From the research directory run `python -B triples/verify_72.py`.
With the unchanged label table already checked in both directions,
`--skip-flows` skips those two checks. The [generator](descent72.py)
recomputes both tables and compares them by default. The [independent
replay](audit72.py) uses the earlier alternative label and partition
algorithms, a largest-class recursion and exact fractions.

The result assumes the common real curve family and geometric prices,
including the flex incidences, the disjoint class expansions, the
group order on actual segments, the angular projection and the
interpretation of the finite label constraints. These assumptions
require geometric review. The scripts do not prove them. No Lean
formalization of this extension is claimed.
