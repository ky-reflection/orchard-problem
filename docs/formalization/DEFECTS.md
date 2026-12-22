# Real defect counts and edits

[Real definitions](REAL.md) · [Ledger](OBLIGATIONS.md) · [Small cases](SMALL_CASES.md)

## D2-BUDGET

Take any finite set $S$ of real affine points. Write $n=|S|$, $T$ for
its [exact three-point line count](../../Orchard/Basic.lean), $O$ for
the ordinary count and $y$ for the four-point count. Define
$$
X=\sum_{r\ge5}\binom r2 t_r,\qquad e=O+6y+X.
$$
Here $t_r$ counts determined lines containing precisely $r$ points.
The [pair partition](../../Orchard/PairCount.lean) yields
$6T+2e=n(n-1)$ even for a pencil or an empty set. The
[integer version](../../Orchard/Budget.lean) supplies the actual equation
to `OrchardRange.pair_budget`. Thus a violation $T>F(n)$ implies
$$
e\le n-4-2[3\mid n].
$$
Every line containing $a\ne3$ originals consumes $\binom a2$ defective
pairs. For $n\ge7$ a violation therefore gives $a(a-1)\le 2(n-4)$ on
every line, including a three-point line. `Violates.maxLine_cap` applies
to the maximum over the determined lines. Its value is defined to be zero
if the family is empty.

[Defective neighbours](../../Orchard/Degrees.lean) of $p$ are the other
originals on lines through $p$ containing a number of originals different
from three. For each $r\ge2$ the partners at multiplicity $r$ are counted
$r-1$ per incident line. For every $p\in S$ this gives
$$
d(p)+2t_3(p)=n-1,\qquad \sum_p d(p)=2e,\qquad \sum_p t_3(p)=3T.
$$
In particular the parity of each degree is fixed. If there are no
high lines the defect degree equals the number of ordinary lines
through the point.

For $A\subseteq S$, put $B=S\setminus A$. [The cut](../../Orchard/Cuts.lean)
counts defective pairs with first point in $A$ and second point in $B$.
Let $e_A$ count internal defective edges. All line sizes are still
measured in $S$. Sectioning ordered pairs by the first endpoint and
swapping endpoints give
$$
\sum_{p\in A}d(p)=2e_A+c(A),\qquad
e=e_A+e_B+c(A),\qquad
c(A)\equiv |A|(n-1)\pmod2.
$$
The two orientations of every internal edge are paired using the
lexicographic order. For even $n$ every zero cut has an even-sized side.

### Forced low degrees

For $T\ge F(n)$, [`savings_eq`](../../Orchard/Sparse.lean) gives
$e+b=n$ with $b=\gcd(n,3)+3(T-F(n))$. A violation forces $b\ge4$.
For odd $n$ each positive degree is at least two, so at least $b$
points have degree zero. For even $n$ every degree is one or at least
three, forcing at least $n/2+b$ leaves. A leaf lies on $(n-2)/2$
triples. Any such triple containing a nonleaf has the form `line p q`
for some nonleaf $q$. These lines are at most as numerous as the
nonleaves. This proves at least $b-1$ all-leaf triples through each leaf.

These results supply the first degree estimates in
[the signed defect analysis](../../research/triples/defect.md). The
crossing identities, reduced graph and face structure require further
geometric arguments.

## S-EDIT and S19-RETAIN

For a new point $p$, [the change in the triple count](../../Orchard/EditPoints.lean)
is the number of old ordinary lines through $p$ less the number of old
triple lines through $p$. Upon deletion of $p$, four-point lines through
it become triples. For [two insertions](../../Orchard/EditPair.lean) the
only interaction is the connector. If it contains $j$ old points, add
the following correction to the sum of the two separate gains.

| $j$ | 0 | 1 | 2 | 3 | at least 4 |
|---|---|---|---|---|---|
| Correction | 0 | 1 | −2 | 1 | 0 |

For [a set of insertions](../../Orchard/EditFamily.lean), each earlier
insertion can add at most one new ordinary line through a later one.
A uniform cap $a$ on the original ordinary incidences at the $r$ new
points therefore bounds the total gain by $ra+\binom r2$. This estimate
also permits high lines in the resulting configuration.

Fix the [19-point realization](../../Orchard/NineteenResult.lean) at
any real root of its defining cubic. It has [15 ordinary lines](../../Orchard/NineteenEdges.lean)
and [52 triples](../../Orchard/NineteenTripleList.lean). The central point
belongs to six triples and all others to at least eight. At a point
outside the set, [at most three ordinary lines](../../Orchard/NineteenExtension.lean)
can meet. Moreover if two meet, [none of the original triples](../../Orchard/NineteenDisjoint.lean)
passes through that point. The latter check tests the dual determinants
of two ordinary lines with disjoint endpoints and each of the 52 triples.
The finite checks use kernel reduction over the original integer
coefficient algebra.

Consider a set of 20 points retaining exactly $19-k$ originals. Delete
the $k$ missing points first. For $k>0$ at least
$8k-2-\binom k2$ triples disappear, allowing a correction for repeated
counting at each pair of deleted points. No high lines existed. Through a
new point there are now at most $\max(3,1+k)$ ordinary lines. Indeed if
at least two original ordinary lines went through the point, none of
the original triples through it could turn into another ordinary line.
Otherwise each deletion can create at most one.

Applying the insertion estimate gives [these bounds](../../Orchard/NineteenRetention.lean).

| Exact number retained | 19 | 18 | 17 | 16 |
|---|---|---|---|---|
| Upper bound for $T$ | 55 | 53 | 51 | 55 |

[Inserting $(-84,84)$](../../Orchard/NineteenBest.lean) attains 55 while
retaining all 19 points. Thus `Nineteen.best_retaining` gives an exact
greatest value of 55 for each **minimum** retention from 16 through 19.
The table makes no claim of attainability at exact retention 16, 17 or
18. This rules out 57 or more in this class. The unrestricted 20-point
question remains in [the separate ledger](SMALL_CASES.md).

### Projective retention

[`Nineteen.Frame.best_projective`](../../Orchard/NineteenOverlap.lean)
takes the greatest value over the set of **all** nonsingular real
projective transformations and all affine sets of size 20. The same
threshold of at least 16 common points gives a maximum of 55. The
labels outside the overlap are allowed to land at infinity. A new
chart avoids both finite families at once. [The frame calculations](../../Orchard/NineteenFrame.lean)
control determinants under the transformation and the
[pullback](../../Orchard/NineteenPullback.lean) transfers the exterior
bounds. If only the labelled collinearity table is prescribed, the
weaker [`Model.insert_le_57`](../../Orchard/NineteenModel.lean) bounds a
one-point extension by 57.

## Ordinary lines and small even cases

[`Projection.separating`](../../Orchard/Projection.lean) chooses a shear
making all horizontal coordinates distinct. Thus every determined
line has a finite slope. Minimize the positive vertical distance from
an original $E$ to a determined line. Two points $P,Q$ of this line
strictly on the same side of $E$ in horizontal order, with $P$ farther
away, give a smaller positive distance from $Q$ to $PE$. Indeed the
ratio to the original distance is $|x_Q-x_P|/|x_E-x_P|<1$.
So there is at most one original per side. This proves
[`ordinary_of_noncollinear`](../../Orchard/Sylvester.lean) and its
specialization to sets with a triple line and at least four points.

[Parity alone](../../Orchard/SmallBounds.lean) gives upper bounds 48 at
18 points and 60 at 20 points. In either of the two highest cases at
each size [`paired_18` and `paired_20`](../../Orchard/SmallEven.lean)
exclude high lines. At 48 or 60 every vertex has ordinary degree one.
At 47 there are 12 ordinary lines and at least three leaf-to-leaf
edges. At 59 the corresponding counts are 13 and at least four.
These reductions do not exclude the cases.

## The Kelly–Moser bound

[Theorem 3.6 of Kelly and Moser](https://doi.org/10.4153/CJM-1958-024-6)
gives $7t_2\ge3n$ for noncollinear real points. Our
[Lean proof](../../Orchard/KellyMoser.lean) derives this for the real
affine statistic, with arbitrary line multiplicities. At each original
$p$ use [exposed normalized lines](../../Orchard/KMExposed.lean) to
define the neighbours. Writing $d_2(p)$ for the ordinary incidence
degree and $v(p)$ for the neighbour count, [the row bound](../../Orchard/KMLocal.lean)
is $6\le3d_2(p)+2v(p)$. For an ordinary line, [the column bound](../../Orchard/KMColumns.lean)
is four, from two binary choices at its endpoints. Summing and using
$\sum d_2=2t_2$ gives $6n\le14t_2$. If the ordinary lines form a
perfect matching, [equality of the neighbour totals](../../Orchard/KMEquality.lean)
forces exactly two neighbours per original and all four corners per
ordinary line.

[The odd cases](../../Orchard/SmallOdd.lean) combine this bound with
the exact defect count. All four rows below have no high lines.

| Size | Candidate $T$ | Ordinary lines | Isolated vertices, at least |
|---|---|---|---|
| 17 | 41 | 13 | 4 |
| 17 | 42 | 10 | 7 |
| 19 | 53 | 12 | 7 |
| 19 | 54 | 9 | 10 |

These are necessary conditions on the remaining candidates. The same
file proves the preliminary upper bounds 67, 73 and 81 at 21, 22 and
23 points respectively.

## Paired grids

At the candidate counts the [pivot lemmas](../../Orchard/SmallPivots.lean)
give two axes. The [chart proof](../../Orchard/KMChart.lean) sends
their line to infinity and proves injectivity and the exact determinant
criterion on the remaining originals. The [double fibres](../../Orchard/SmallGrid.lean)
are real point conditions. In the table each of the $m$ used rows and
each of the $m$ used columns contains two of the $2m$ remaining points.

| $n$ | Assumption on $T$ | Points on the axis line | $m$ |
|---|---|---|---|
| 17 | at least 41 | 3 | 7 |
| 18 | at least 47 | 2 | 8 |
| 19 | at least 53 | 3 | 8 |
| 20 | at least 59 | 2 | 9 |

For odd sizes [the third direction](../../Orchard/SmallDiagonal.lean)
has at most two points in each fibre, and at least $m-1$ doubled
fibres. In the perfect matching cases (48 at 18 and 60 at 20),
[the exposed corners](../../Orchard/KMBoundary.lean) leave a smaller
grid with $m-2$ used rows and columns, still with all fibres doubled.
These restrictions precede the individual case exclusions and the
[archived certificate checks](SMALL_CASES.md).

## Relations among ordinary matching edges

In the perfect matching case without high lines, orient a relation
between ordinary lines using which endpoints are exposed. The
[extremal coordinate calculation](../../Orchard/KMExtremal.lean)
leads to [disjoint exposure lists](../../Orchard/KMCommon.lean)
and [exclusion of mutual arcs](../../Orchard/KMMutual.lean).
For more than six originals, each edge has four distinct incoming
and four distinct outgoing relations. [Counting them](../../Orchard/KMGraph.lean)
requires at least nine ordinary lines and hence at least eighteen
points. For eighteen points with 48 triples the relation is a tournament.
For twenty with 60 triples each edge has a unique unrelated edge.
The same argument proves the formula as an upper bound at 8 and 12
and gives at most 27 triples at 14. The following argument now excludes both
large candidate counts.

### A matching requires at least 22 points

Suppose two ordinary lines are both exposed at a point and one has
an endpoint exposed at the other. Put the latter line at infinity.
The [coordinate chart](../../Orchard/KMAffine.lean) gives two families
of doubled rows. [The signs at the corner](../../Orchard/KMSector.lean)
put just one of the two axis partners of a specified point in the
strict positive half of its axis. But the counts strictly to the right
and strictly above are both even. The [parity identity](../../Orchard/KMParity.lean)
then contradicts the paired negative slopes in this configuration.

Consequently every exposed point on the four-corner list of an
ordinary edge also exposes an unrelated edge. If only one unrelated
edge were available, their lists of four corners would coincide.
At one such corner the four distinct axis endpoints need four
distinct partner corners. Only three are available. The
[matching proof](../../Orchard/KMGraphBound.lean) therefore gives
at least two unrelated edges in addition to the eight related ones.
The ordinary matching has at least eleven edges for more than six
points without high lines. For even sizes from 8 through 20 the
pair deficit strictly exceeds half the size. In particular
`Small.upper_18_47` and `Small.upper_20_59` rule out 48 and 60
directly for real sets, independently of any classification replay.

### Three directions for the next two candidates

At 18 points with 47 triples or 20 with 59, the ordinary graph has
no high-line corrections and the sum of the degrees above one is
six. The [nonleaf degrees](../../Orchard/SmallSurplus.lean) must be
$(7)$, $(5,3)$ or $(3,3,3)$. The number of ordinary edges among
these vertices can take at most one, two or four values respectively.

Choose a leaf paired to another leaf. [The partner argument](../../Orchard/SmallLeafTriangle.lean)
finds a triple through the chosen point with a second endpoint of
a matched leaf pair and a third leaf. Using this line at infinity
[produces three directions](../../Orchard/SmallDirections.lean).
There are 15 or 17 finite originals. Each direction has a single
one-point fibre, all others have two points. The three singletons
are distinct and at least two are leaves. The coordinate map is
injective and preserves collinearity in both directions. These are
necessary conditions at 47 and 59. The sectors and their exhaustive
exclusions still require separate proofs.

## Separation at a leaf pair

Suppose there are $2m+2$ originals with $m>0$ and no high lines. Suppose
$p,q$ span an ordinary line and each is incident to no other ordinary line.
Among the **other** ordinary lines, at least $\lceil m/2\rceil$ meet the
open segment $pq$ and at least $\lceil m/2\rceil$ miss it. The
[separation theorem](../../Orchard/WiringSeparation.lean) proves both
estimates for every such real configuration.

Put $pq$ at infinity in the paired chart. The two sectors, distinguished
by the sign of the slope, partition the remaining ordinary lines. For a
single sweep of the $2m$ chart points, compare adjacent entries in positions
$(1,2),(3,4),\ldots$ by their first coordinates. The number of strict
ascents starts at zero and finishes at $m$. A simultaneous triple reversal
cannot increase the number. A pair reversal can gain at most two and
a pair starting at an odd one-based position loses one. Thus a sweep
with $s$ ordinary events of which $q'$ start at odd positions satisfies
$m+3q'\le2s$. See [the adjacent comparison](../../Orchard/WiringGain.lean)
and [the induction on the schedule](../../Orchard/WiringBudget.lean).
The two sectors need the same chart and the same points.

## Odd sets and blocked arcs

Write $n=2m+3$ with $m\ge3$. Assume there are no lines of multiplicity
four or more. Then [the strict odd bound](../../Orchard/OddHalf.lean)
gives $t_2\ge m+2$. Here is the argument.

An isolated original has no incident defect pair. If three such points
are collinear, send their common line to infinity. On the remaining
$2m$ points, the three directions give doubled coordinates $X,Y,X+Y$.
[The three open sectors](../../Orchard/WiringThird.lean) are disjoint.
Each uses at least $\lceil m/2\rceil$ ordinary lines. If $t_2\le m+1$,
the isolated originals must therefore form [an arc](../../Orchard/IsolatedArc.lean),
a set with no three collinear. The pencil through one of them has at
most $m+1$ directions, so there are at most $m+2$ isolated originals.
Parity gives positive ordinary degree at least two for each remaining
point. Thus there must be exactly $m+2$ isolated originals.

Let $I$ be this arc and $B=S\setminus I$. Every pair of arc points
has a unique third point in $B$. For each $p\in I$, the map sending
$q\in I\setminus\{p\}$ to that blocker is a bijection onto $B$.
[Each blocker](../../Orchard/Blocking.lean) pairs all of $I$. The
[product of the signed ratios](../../Orchard/BlockingWeights.lean)
at each pencil gives nonzero weights $w_p$ such that
$w_p L(p)+w_q L(q)=0$ for a pair blocked by $b$ and any affine
linear form $L$ vanishing at $b$.

Choose an odd $d<|B|$ with $2d\ge |B|$, possible for $|B|\ge4$.
The polynomial $\sum_{p\in I}(w_p L(p))^d$ in the coefficients of
$L$ vanishes on the $|B|$ distinct planes $L(b)=0$. By
[interpolation](../../Orchard/Moments.lean) it is identically zero.
Fix any $p$. Pair off the other arc points and take one linear
form per pair vanishing on that pair and nonzero at $p$. A singleton
can be removed by one more form. [Successive coefficient identities](../../Orchard/BlockingMoments.lean)
lower the degree and multiply the weights by these forms, isolating
the nonzero weight at $p$. This is a contradiction.

The actual small-size reductions handle high lines separately. The
resulting real upper bounds at 19, 21 and 23 are 53, 66 and 80.
At 19 an example attains 52. A candidate at 53 has exactly twelve
ordinary lines, no high lines and [seven to nine isolated originals](SMALL_CASES.md#three-saturated-sectors-at-19),
no three collinear.
At size 17 a candidate at 42 has seven or eight isolated originals,
forming an arc.
