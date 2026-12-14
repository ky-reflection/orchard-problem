# Charging the two ends of a boundary edge

Assume the [frontier hypotheses](frontier60.md). Let $m$ be the largest
smooth population. The following comparisons exclude three more pairs.
The gross bound permits intersections of nine throughout. The last
column is the demand less the refined bound.

| $n$ | $m$ | Demand | Gross | Refined | Gap |
|---:|---:|---:|---:|---:|---:|
| 60 | 26 | $62385/724$ | $189/2$ | 77 | $6637/724$ |
| 62 | 25 | $41151/724$ | $143/2$ | $69/2$ | $16173/724$ |
| 65 | 27 | $334983/1448$ | $473/2$ | $461/2$ | $1219/1448$ |

## A payment that survives removal of ears

Start at $P=54$, $p=P/4$, $\lambda=5/2$ with the
[small-support calculation](compact60.md). Let $B$ count **boundary
edges after ear removal** whose unordered retained endpoint degrees
are $(3,3)$ or $(3,4)$. We can deduct $3B/4$ from the piece allowance.
For instance a 35-site piece with 21 chains, two marks and twelve
such edges drops from 11 to 2 units.

Use the [rim rows](polyfan_rim.md) and add the following amounts to the
required charge at the R apex of each **single** flag. Index the flag
by the original G run lengths at its two ends, before deleting ears.

| Original lengths | Extra charge |
|---|---:|
| 3 and 3, or 3 and 4 | $3/4$ |
| 2 and 4 | $5/4$ |
| 2 and 5 | $3/2$ |
| All others | 0 |

These lengths are visible in the [flag data](fan-stars.md#flags-and-g-sectors).
At an end of a single flag, tag 4 is the inactive end of length two,
tag 5 means length four, and tag 1 means length five if the ray has
single flags on both sides and three otherwise.

Consider a component of at least three faces. At a live boundary
vertex of run length $r$, let $t$ count its incident ears. The
[ear argument](polyfan_flex.md#the-local-entry-and-the-cost-of-an-ear)
leaves degree $r-t$. With $u=p-7=13/2$, the original vertex charge
and the deductions at the $t$ flags have sum
$$
 p+u(r-4)-td_r=p+u(r-t-4)+t(u-d_r),
 \qquad (d_3,d_4,d_5)=(1/2,15/4,13/2).
$$
The added charges at the flags with an inactive end raise the
per-ear surpluses to $6,4,3/2$, respectively. At length three or
four reserve $5/2$ per incidence for a possible mark at the other
live end of the ear. At length five the opposite m11 subtraction
pays such a mark by the paired-ear test. Thus at least $3/2$
per incidence remains available in **all** three cases.

For each of the $B$ edges with an endpoint that lost a neighbour,
choose one such endpoint. At most two edges choose any vertex
since its retained fan has just two boundary sides. One incidence
there pays both edges. This includes a new boundary edge exposed
by deleting an ear. If neither end lost a neighbour, the edge
was already on the boundary and the two run lengths are exactly
the retained degrees. Its original single flag pays $3/4$ directly.
The payments in the two cases are disjoint.

All added charges are nonnegative, so the old bounds for small
components and reducible pieces still suffice. For a retained
piece with $v\ge8$, $j$ chains and $s$ marks still due, the new
upper bound in **quarter units** is the positive part of
$$
 24v-54(j-9)-168+10s-3B.                                      \tag{1}
$$
The [integer column](boundary60.csv) has denominator 11584 and
$(X,E,A)$ numerators $(-44824,201856,457568)$. Use the usual demand
$n(n-1)-(2+X+4E)f+12E$ with $f=n-4-2[3\mid n]$.
As in the [high-line test](marks66.md#forcing-two-full-circles-at-26),
20 units per high line suffice for the three cases in the table.
Each gross bound is below demand plus 20, so a violation would
have no four collinear originals. The checker reserves 80 units
before paying for reducible pieces to cover the additional
[comparisons at $(64,27)$ and $(60,27)$](pencil64.md).

## Counting the edges in the label grids

The [small-piece and complete-pair tests](compact60.md) still apply.
A positive piece needs $v\ge30$, $j\ge19$. Up to support 27 a
complete pair still has component size at most 13. For smaller
supports through 23 the original bounds already give zero.
For the other models take the smallest three projection intervals
of a connected piece. Each integer level in each interval occurs.
Their lengths have sum $J\le j$.

For a selected set of $v$ sites in a box draw all possible unit
edges in the [label grid](fan-labels.md). Use $j_0=3v-E_0$ with
$E_0$ the number of those edges. Count provisional boundary edges
by requiring the degree pair in (1) **and exactly one common
neighbour**. Such an edge, if retained with these endpoint degrees,
must be on the boundary. It belongs to a retained triangle, and
two incident triangles would require two distinct common neighbours.

It suffices to evaluate this count in the full unit graph. For
each absent edge $j$ increases by one. At most two extra degree-five
vertices can arise. At most seven provisionally counted edges meet
the endpoints of the absent edge, since each counted endpoint
has degree at most four and a shared edge counts once. If an
endpoint has higher degree, no counted edge uses it. Every counted
edge away from changed endpoints still has at most one common
neighbour and must belong to a retained triangle. Thus each deletion
can increase the mark and boundary terms by at most
$2\cdot10+7\cdot3=41<54$. In particular even one deletion loses
at least 13 quarter units.

Use $s\le\min(6,n_5)$ where $n_5$ counts degree-five sites. For
a single closed circle of size $M=24,25,26$ use also $s\le3,4,3$
respectively. Indeed with normalized collinear sum $r$, a possible
[marked site](polyfan_flex.md#the-step-on-an-integral-cubic)
has pivot $x$ and tangent point $e$ with
$$
 x+2e=r\bmod M,\qquad 3x-r\text{ within three of } M\mathbb Z,
 \qquad x\notin\{e,e-1,e+1\}.
$$
Each pair determines a single site. Translation and reflection
leave $r=0,1$ at 24 and $r=0$ at 25 and 26.

In every box test all subsets down to size 30 while the expression
with $j=J$, all available marks and $B=0$ can still beat the
proposed bound. Discard a subset missing a projection level.
The resulting row bounds are in ordinary units. Full means that
the positive piece uses a single circle of the entire support size.

| Support | Nonfull | Full |
|---:|---:|---:|
| 24 | 0 | 0 |
| 25 | 2 | $11/2$ |
| 26 | 10 | $27/2$ |
| 27 | 32 | 33 |

Through 26 there is at most one positive piece on each cubic.
At 27 the class ceiling is 64 and the nominal triple ceiling 109.
Three pieces in one class exceed 64. Two in one class and another
in a different class require at least $60+52$ nominal triples by
[expansion](fan-labels.md), and three distinct classes need at
least $3\cdot52$. For two pieces in different classes their sizes
sum to at most $109-2(19+3)=65$, which also covers one class.
Checking $v,w\ge30$, $v+w\le65$ with the two chain lower bounds
$\lceil\sqrt{12v-3}\rceil,\lceil\sqrt{12w-3}\rceil$ and six marks
in total gives at most 32 units.

## The 52-site case at 27

A 27-row exceeding 32 must use a full circle with normalized sum
zero. The only possible selected set has 52 sites, $j_0=27$,
six degree-five sites and twelve counted edges. It gives at most
132 quarter units, so an omitted edge would drop it below 128.
In the [circle coordinates](fan-labels.md#integer-labels-away-from-a-pair-of-circles)
all three coordinates are in $[-4,4]$. Equivalently these are
all triples with sum zero modulo 27 whose cyclic gaps are at
least three and differ by at most twelve. Call this 52-set $H$
and a row exceeding 32 a peak.

**Two peaks cannot meet in nine points.** Assume no high lines,
as ensured by the gross comparison. In a shared nine-set let $T$
be the number of internal triples and $D$ the number of tangent
pairs on one circle. By the [completion test](double68.md)
the triple systems agree and $3T+D_1+D_2\ge36$. At least one
side scores $3T+2D\ge36$. On the sum-zero 27-circle exactly
three nine-sets do so, the three residue classes modulo three.
Write $h$ for the number of internal triples in $H$.

* For the zero class $(T,h)=(10,7)$. Every nine-set on the other
  circle with $T=10$ has $h\ge4$.
* The other two classes have $(T,h)=(9,6)$. For every nine-set
  with $T=9$ each pivot has five directions to its eight partners,
  three double and two single. Count the pivots at which the
  single directions are consecutive cyclically. This count is
  six on the two classes. Every nine-set with $T=9$ and count
  six has $h\ge4$. Use the [folded pencil calculation](order61.md#comparing-pencils-at-shared-points)
  with modulus 54. Cyclic adjacency of the two singles is intrinsic
  to the common directions.

These small enumerations can retain just scores at least 27 since
$T\ge9$. In both cases $h_1+h_2>T$, forcing some common triple
to be a retained G vertex on both curves. Its three supports
and the six surrounding supports then belong to the intersection.
On the high-scoring side they include consecutive circle indices,
impossible in one residue class modulo three.

## Packing and replay

For each decreasing prefix of $q$ contributing rows of total size
$S$ use the [balanced load bound](middle60.md)
$L(n,S)=\sum_{i=0}^{S-1}\lfloor i/n\rfloor\le9\binom q2$.
There are at most $\lfloor n(n-1)/180\rfloor$ such rows by
disjointness of the retained sites.

At 60 and 62 every pair of full rows of sizes 25 and 26 has
intersection at most six. The previous nine-point test excludes
nine. The largest scores $3T+2D$ at sizes seven and eight on
either circle are 20 and 26, below 21 and 28. Thus for $b$ full
rows deduct $3\binom b2$ from the intersection budget and use
$L(n,100)>6\binom42$ to cap $b$ at three. Full adds $7/2$ units
to either nonfull rate.

At 65 only seven 27-rows and one 25-row can meet demand at the
gross rates. Here $L(65,214)=252=9\binom82$, so every pair would
meet in nine points. At most one 27-row can be a peak. More
generally deduct $\binom b2$ for $b$ peaks and charge 32 instead
of 33 for each other 27-row.

[boundary60.py](boundary60.py) verifies the local rows, the
boxes, the nine-point counts and the packing comparisons.
The optional `--propose` regenerates the column with SciPy.
[polyfan_side_audit.py](polyfan_side_audit.py) replays 85,674
local comparisons in all orientations and 3,310 high-line comparisons.
[audit_boundary60.py](audit_boundary60.py) peels extreme rows,
counts common neighbours with bit masks, checks all 4,686,825
nine-subsets independently and packs by forward iteration.
Run `python -B verify_frontier60.py` from this directory for the
full frontier replay. These are conditional arithmetic certificates.
