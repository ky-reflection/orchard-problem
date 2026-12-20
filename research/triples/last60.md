# The last seven smooth populations at 60

Under the [geometric assumptions](frontier60.md), the maximum
number of three-point lines on 60 real points is **571**.
The [construction](cubic.md) attains this. By the earlier
[high-line](euler65.md) and [population](opening60.md) arguments
a violation has 572 triples, 54 ordinary lines, no high line and
a largest smooth cubic population $m=42,\ldots,48$.
Use the [pair-weight bounds](lists60.md) throughout.

At $P=48$ and four per mark the required total is
$1298031/2962=438+675/2962$. The unmarked price of a piece is
$D(v,j)=6v-12j+66$, with $v$ sites and $j$ chains. Use the
[signed piece test](opening60.md#three-prices) for small pieces.
Every positive contribution, including marks, requires at least
21 sites and 21 smooth originals. There are at most six marks
on each integral cubic in total.

## Secondary cubics

Use the [small support proof](small64.md) at the new rate.
Here a full circle means the whole smooth set on this curve is
a closed circle. The prices below include marks.

| Size | Other | Full |
|---:|---:|---:|
| 21 | 2 | 6 |
| 22 | 8 | 12 |
| 23 | 16 | 22 |
| 24 | 24 | 30 |
| 25 | 34 | 40 |
| 26 | 46 | 48 |

The [check](small60.py) uses projection boxes and induced
degree-five sites as at [the opening sizes](opening60.md).
For a circle of order 22, 24 or 25 impose the additional limits
3, 3 or 4 from the pivot and tangent ranks. Each retained mark
in the circle piece requires such a pair, even for a circle
smaller than the full population. For full circles of order
23 through 26 the unmarked bounds are 6, 18, 24 and 36, with
4, 3, 4 and 3 possible marks. The two-class cutoffs are
41 through size 24, 45 at 25 and 53 at 26. For two pieces
use either this cutoff or the single-domain size as applicable,
adding the two grid prices and 24. Three pieces in different
classes exceed the nominal budget, and with two in one class
the sum of their class sizes would be at least 63.
For a complete mixed pair of orders 11 through 13 use
the lifted strip at $j\le\lfloor(V+14)/2\rfloor$,
$V=N(N-5)/2$. Its unmarked bounds are at most $-30,-12,-6$
respectively in the tested range. Larger $j$ costs nothing
even after marks. The separate small circle contributes zero.

Use the [balanced intersection bound](small64.md#nine-common-originals)
on every decreasing prefix of $r$ secondaries. For total size $h$
and $b$ full circles including $c$ full 22s, require
$$
 F(m,9r)+F(60-m,h-9r)\le9\tbinom r2-\tbinom b2+\tbinom c2,
 \qquad F(a,u)=\sum_{i=0}^{u-1}\lfloor i/a\rfloor.
$$
At most nine originals per secondary lie inside the primary.
The lower bound uses this maximum because every secondary uses
at least twelve outside and $9(60-m)<12m$.

There is one additional exclusion. At $m=42$ five supports of
size 22 with at least four full would need equality
$F(42,45)+F(18,65)=3+87=90$. Fewer than 45 incidences inside
would increase the sum. Thus each outside point belongs to
three or four supports and every pair of supports shares nine
points. Every full 22 has at least thirteen outside points, each
shared with another full 22. By the nine-point test all must be
even ranks in the normalization of this circle, which has only
eleven even positions.

Consequently the secondary totals at $m=42,\ldots,48$ are at
most $54,48,40,30,22,12,6$ when every secondary has size at
most 26. At 45 the bound falls to 24 without a full 24-circle.
The only larger possibility is a size-27 secondary at $m=42$
by Bézout. Its [unmarked bound](exclusive68.py) is 54 and a
third support has size at most $60-42-27+27=18$.

## Ordinary class comparisons

Use the [actual segments](fan-labels.md#actual-segments-and-classes)
and [dense class comparisons](fan-labels-dense.md). Complete pairs
are checked separately. A path class has three positions on one
path (AAA), two on one and one on another (AAB), or one on each
of three paths (ABC). A class has a fixed literal sum of local
ranks. All occupied ranks are interior and two on one path have
gap at least three. Class bounds concern sizes of sets of sites.
A connected piece within a class also satisfies the projection
interval test.

The nominal budget $U$ is $\lfloor(3594-3m(60-m))/6\rfloor$.
Use the [class partition](twopath65.md#class-and-piece-prices)
with single class bound $A$ and pair cutoff $S$. A class of
size $v$ uses at least $v+J(v)+3$ nominal triples, where $J$
is the least chain count from the [domain capacities](audit_fan_bills.py).
Partition into pieces, capping each unmarked price by its grid
price and the ordinary piece limit. For pairs above $S$ use
[the profile comparison](pair_profile.py) with the same limits.
These comparisons are applied when no exceptional piece treated
below is present. They still allow the full domain sizes of the
exceptional models, unless the model itself is excluded.

| $m$ | $U$ | $A$ | $S$ | Piece | Primary before marks | Pair profiles | AAB tests up to reflection |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 42 | 221 | 146 | 152 | 360 | 360 | 0 | 0 |
| 42 with a full 27-circle | 221 | 146 | 145 | 336 | 336 | 1 | 0 |
| 43 | 233 | 153 | 153 | 360 | 366 | 0 | 0 |
| 44 | 247 | 153 | 153 | 372 | 372 | 95 | 6 |
| 45 | 261 | 153 | 153 | 384 | 384 | 1373 | 16 |
| 46 | 277 | 153 | 153 | 390 | 390 | 1759 | 39 |
| 47 | 293 | 153 | 156 | 402 | 402 | 763 | 71 |
| 48 | 311 | 153 | 159 | 408 | 408 | 488 | 119 |

The [selection bounds](lists60.md) remove all path and split
lengths from 44 on. At 42 and 43 remove the stated path sums
and oval sizes only. At shorter lengths use padding for the
piece price, and still price each actual path length in pair tests.

### A secondary of size 27

For $m=42$ with a full 27-circle also remove path sums 56 through 64
at length 41 and 55, 68 at length 42. Remove splits of lengths
41 and 42 with $N\le28$. At each such sum or split, deleting
any nine positions leaves at least 52 forced triples by the
[deletion recurrence](deletion64.md). Use only the exact rank
sum, or only the mixed triples from the oval at each parity.
Thus at least 52 triples are disjoint from the secondary. There are
at least $27\cdot24/6=108$ internal triples. Now
$$2(572-52-108)+54<27\cdot33.$$
This contradicts the cross-pair count.

For a **nonfull** secondary we use the ordinary 42 row.
The secondary price is at most 54. The two-class cutoff is 55
and the largest single domain has 57 sites, omitting the
27-circle. The sum of the two grid prices through 57 sites is
at most 30. For one piece through 34 sites the grid price
is at most 24. For larger pieces use the
[induced graph test](opening60.md) at target 54. There are
212 subsets left before restricting pivots. In the circle case
the order is 26 and the three pivot-tangent records suffice.
For paths and splits apply the [pivot windows](pivots62.md).
All interior path ranks occur, ruling out concatenation on a
rank model. A smaller actual split would already be covered by
the smaller domain tests. Hence the full path and oval lengths
can be used in these windows. This proves the 54 bound without
a lower bound on triples inside the nonfull support.

## Two paths carrying an AAB sum

For paths of lengths $x,y$ write $A$ for the repeated path and
$B$ for the other. Pad the piece calculation through total size
$\min(m,43)$. At larger totals enumerate every sum where the
domain exceeds $A$ in the table or can exceed the piece limit.
Simultaneous reflection replaces $t$ by $2x+y-3-t$.
Use [the two-path tests](twopath65.md#an-aab-triple-and-two-actual-paths)
with $n=60$, $f=54$. For $u=x+y$ and $d_i$ internal partners at
point $i$, require
$$
 60-u+\sum_i\max(1,2u-61-d_i)\le108.
$$
Here the summand follows from the $u-1-d_i$ remaining selected
partners, of whom at most $60-u$ can use outsiders, and odd
ordinary degree. Use all triples of distinct originals for the
partner counts, including endpoints and short gaps.

### Shifted origins with spare positions

At $m\ge45$ every shifted pair still needing comparison has
$u=45$. Denote the displacement by $g$ steps. Translate both
paths by $-\min(0,g)$ to a set $I$ with extrema $0,S$. Reflect
the translated collinear sum to $\sigma\le3S/2$ as necessary.
The check has $S+1-u<\min(x,y)-1$, so the real period exceeds
$S$ by the [enclosing interval argument](twopath65.md#two-paths-inside-one-interval).
Let $k=60-m$ and $L=L(u,T)$ from the [selection bound](lists60.md).
For finite step order $q$ the selection lies in a closed coset.
By its occupancy test and exterior chord cap,
$$
 q\ge q_0=\max\{H_0(u),8\lceil(L-(m-u)\lfloor u/2\rfloor)/k\rceil-45\}.
$$
Here $H_0(u)$ is the least grid size $H$ for which some
$u\le a\le\min(H,m)$ has
$(60-a)(2a-59)\le54+2k\lfloor(H+45)/8\rfloor$.

In all these comparisons $S<\sigma$ and $q_0>3S-\sigma$.
Use [shared widths and levels](arc65.md#widths-on-one-path)
on the enclosing interval for $k$ off-curve points, counting
selected tangencies separately. For each hole $z$ of $I$ add
$\min(k,C_z)$ where $C_z$ counts pairs completing at $z$.
This bounds the number of pairs and the number of available
directions at the off-curve points. If $z$ is a smooth spare,
the entire contribution at this level is at most $C_z$, so add
only $(C_z-k)_+$ for that spare. Other spare residues outside
$I$ use their full completion counts. Take the largest $m-u$
extra contributions. Recount residues modulo each $q$ from
$q_0$ through $\max(q_0,2S+1)$, which includes a representative
for larger and infinite orders. No two literal completions can
coalesce after $2S$, and no completion then acquires a new
representative inside the interval. The total always falls
short of $L$.

### A single expensive piece

After the two-path and shift tests, no AAB domain exceeds the
single-class limit. An actual AAB piece above the ordinary
piece limit can remain only for $m=44,45,46$, with $u=44,45,45$
respectively. In each surviving record set all other sums on
these paths have fewer than 21 sites. At most one spare original
remains. It cannot supply another segment, and another step has
at most the four endpoints and this spare. The expensive
piece leaves fewer than 21 sites in its own domain by the grid
inequality. Thus only this piece can have positive signed price.

At a [retained mark](polyfan_flex.md) the site is
$(z,e-2,e+2)$ in step coordinates, with the last two positions
in one consecutive list. They must lie on $A$, so the pivot
$z$ lies on $B$ with two neighbours on each side. Every attached
flex lies in $[1,y-2]$. On a circle the period exceeds $x-1$
and $3(y-3)<2(x-1)$. At most two flexes fit and each pays at
most twice. A line has at most one flex.

At $m=44$ the raw piece price is at most 384. At 384 the interval
box must be full with every unit edge present, since every box
has price at most 384. Among degree-five sites with the two
$A$ ranks differing by four, the span of the possible pivots is
less than $(x-1)/3$. Four marks would require two marks at each
of two flexes. The two pivots at a flex bracket it, including the
case of an occupied flex. Their overall span would be at least
a third of the period. Consequently the price including marks
is at most $\max(384+12,378+16)=396$.

At $m=45$ and 46 the piece price is at most 396. At 45 and
price 396 the records force at least 90 triples after any
nine deletions. An additional full 24-circle would have at
least 84 internal triples, impossible since
$2(572-90-84)+54<24\cdot36$. Use 24 for the secondary total
here. The exceptional bills, with all marks and secondaries,
are at most $436,436,434$ at $44,45,46$ respectively.

## Three distinct paths

At $m=47,48$ the simple grid price up to 138 sites is at most
402. An ABC class of at least 139 sites needs at least 47
originals. The [domain check](abc60.py) finds four such domains
at 47 and 32 at 48, including all shorter lengths. No second
positive signed piece can accompany a piece exceeding the
ordinary limit here.

Indeed another step has at most seven available originals.
At the same step a further path cannot fit. For the other sums
on these three paths check the following necessary conditions.

* Two ABC sums have separation at least $\max(z,x+y-1)$
  for sorted lengths $x\le y\le z$. The longest path requires
  order at least $z$ and two paths on the same component have
  a disjoint total span of at least $x+y-2$.
* For an AAB sum $j$ obtained by replacing a path of length $k$
  in an ABC sum $t$ with one of length $b$, require $j-t\ge b$
  or $t-j\ge k$. Otherwise the two paths have a common point.
* Test all AAA sums on all three paths.

Every other permitted sum has fewer than 21 sites. The ABC
domain has at most 147 sites and the large piece uses at least
139. No mark can belong to an ABC piece since $e-2,e+2$ are
in the same segment. Hence use just its grid price. At 47 this
fits even after adding 12. At 48, adding 6 leaves only
$(15,16,17)$ and $(16,16,16)$ with sum 22 up to reflection.

### The ordinary degrees for these two triples of lengths

All 48 smooth originals are on the three paths. Let $d_i$ count
their partners in internal triples. We must have
$$12+\sum_{i=1}^{48}\max(1,35-d_i)\le108.$$
The step order $q$ is at least 30, by the span of two paths
on one component. Thus 22 is the only ABC sum. If there is
no triple using exactly two distinct paths, minimize each
path's contribution separately over its possible pure sums
modulo $q$, keeping the ABC triples. It suffices to use
$30\le q\le49$ since the literal pure sums lie in $[0,48]$.
The lower bounds are 170 and 168, respectively.

Otherwise relabel the paths as $A,B,C$ of lengths $a,b,c$ so
that a two-path triple replaces $A$ with $B$ or vice versa
in ABC. Their origins differ by an integral number of steps.
Orient the pair of names so $B$ starts $g$ steps after $A$
with $a\le g\le26$. This follows by comparing the two rank sums,
both in $[0,48]$, one equal to 22. Disjointness also requires
$q\ge g+b$.

If $C$ is outside this step coset, internal triples have one
entry from $C$ or three. Without CCC the cross pairs to $C$
give $T\le\lfloor(a+b)c/2\rfloor$ and $L(48,T)>12\cdot24$.
With CCC twice the origin difference belongs to the step
subgroup, so a closed coset of size at most $2q$ contains all
points in the finite-order case. As $H_0(48)=91$, require
$q\ge46$. Count ABC and the sums $22+g$ on AAC and $22-g$
on BBC modulo $q$, using only odd degree on $C$. Enumerating
through $q=97$ suffices for all larger orders as well. Every
case exceeds 108.

If all are in the same coset, let the cyclic origin gaps in
steps be $g,h,k$, with $h\ge b,k\ge c$, $q=g+h+k\ge91$.
The order here is by integer step indices. In infinite order
one of $h,k$ is an unbounded gap, represented below by a
sufficiently large integer. For AAA, BBB, CCC the shifts
relative to 22 are $g-k,h-g,k-h$. For AAC, BBC, ABB, ACC,
BCC, AAB they are $g,-g,h,-h,k,-k$. Keep just the literal
sums in $[0,48]$. No wrap can contribute, since the two gaps
complementing any one sum to at least 30. For a difference
of gaps, adding the period to a negative shift adds at least
two gaps after cancellation, and likewise for subtraction.

If the smaller of $h,k$ exceeds 60, reduce both equally to
make that smaller one 60. If their difference exceeds 60 in
absolute value, decrease the larger until the difference is 60.
These changes keep $q\ge91$ and preserve all sums in range
since $g\le26$ and all three lengths are at least 15. Thus
testing both gaps through 121, with minimum at most 91, suffices.
The least
ordinary degree total is 170 for either triple of lengths.
This excludes the last two ABC models.

## The three largest classes at 48

The [partition check](triplet60.py) treats the two largest
classes of positive unmarked price first, with sizes $v\ge w$,
$v\le153$ and $v+w\le159$. Pairs beyond the cutoff have already
been checked by the profiles. Test the remaining budget with
classes of size at most $w$. There are 199 choices of $v,w$
for which this could exceed 408. Each needs $v+w\ge140$.
In all 199 cases the bound drops to 408 or less when subsequent
sizes are at most $\min(w,\max(43,201-v-w))$. Thus to exceed
408 there must be three classes of size at least 44, two of
total size at least 140 and all three of total size at least 202.

Apply the [three-class test at 65](twopath65.md) with these
new cutoffs. Classes of size at least 44 and 70 respectively
require at least 23 and 28 participating interior positions.
Since $23+28>48$, each of the other two classes must share
the largest class's step. Complete pairs have already been
excluded.

* For a full oval of size $N$ no path-only class fits since
  its interior count is at most $\min(N-2,48-N-2)<23$.
  One path has length at most $N$, and several paths have
  combined span less than $N$. Three splits on distinct paths
  fail the size tests.
* For a full pseudoline circle partition at most $48-N$ into
  oval path lengths $x_i$ with $\sum(x_i-1)<N$. Test the lone
  circle, each repeat, and each pair of separate paths. A lone
  circle with a repeat forces closure, tested at order $2N$.
  No triple of classes passes.
* With paths only, enumerate nonincreasing partitions of at
  most 48 into participating lengths, each at least four.
  Test every multiset of three path names and literal sum.
  Two equal multisets require separation by at least the
  longest path, strengthened to the closed-grid minimum for
  AAA. When just one path is exchanged the two formal intervals
  of completions must be disjoint as in the ABC comparison.
  Order the three upper bounds from largest to smallest before
  applying the three thresholds.

This leaves 274 candidates, all AAA, AAB, ABB on two paths
using all 48 positions. Require the AAA and AAB sums in the
two-path test. No surviving record set contains the indicated
ABB sum.

There is also a direct check of this last contradiction. For
each $x\ge y\ge4$ with $x+y\le48$, count the interior triples
at each AAA, AAB and ABB sum $i,j,k$ with the same gap rules.
After the three size tests retain differences $i-j$ and $j-k$
outside $(-y,x)$. Grouping by $|i+k-2j|$ gives

| Absolute difference | 48 | 49 | 50 | 51 |
|---:|---:|---:|---:|---:|
| Candidates | 78 | 108 | 86 | 2 |

The AAA and AAB sums put both paths in a single closed step
coset. Subtracting twice the AAB relation from the sum of
the other two shows that $(i+k-2j)h=0$ for the common step
$h$. This contradicts the minimum order 91 in every column.

## Totals and replay

Add 24 and the appropriate secondary allowance to each ordinary
primary bound. Also include the exceptional AAB and ABC prices
above. The final upper bounds for $m=42,\ldots,48$ are
$438,438,436,438,436,438,438$. This contradicts the demand in
every case with minimum gap $675/2962$.

From this directory the following commands test the new argument
and then replay the complete range.

~~~text
python -B bridge60.py
python -B audit_lists60.py
python -B audit_bridge60.py
python -B verify_frontier60.py
~~~

The [primary calculation](bridge60.py) uses integer prices and
exact comparisons. In addition to the [reverse pair checks](audit_lists60.py),
the [alternate calculation](audit_bridge60.py) recomputes class
payments forward, enumerates secondary multiplicities, checks
deletions by direct residual degrees and reconstructs costly
two-path models from interval cuts. For the aligned three-path
case it uses actual origin offsets modulo the order and counts
the partners directly from unordered triples. These replays use
the same geometric reductions. No Lean formalization of these
reductions or of the new finite checks is asserted.
