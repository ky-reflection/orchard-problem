# Central path sums inside the open populations

Under the [frontier hypotheses](frontier60.md), take $s$ consecutive
originals on an [actual path](fan-labels.md) on a primary cubic of
smooth population $m$. Number the selection from $0$ through
$S=s-1$. Suppose their group relation for collinearity has rank
sum $t$ (modulo the step order if finite). Let $G$ count the
three-point lines wholly outside the selection. The following
combinations are impossible in a violation.

| $n$ | $s$ | $m$ | Excluded $t$ | Required $G$ | Least list gap in units of $1/10000$ |
|---:|---:|---:|---:|---:|---:|
| 61 | 41 | 41 | 59–61 | at least 4 | 1281 |
| 61 | 43 | 43–49 | 58–68 | any | 314 |
| 62 | 43 | 43 | 60–66 | any | 1968 |
| 62 | 44 | 44–49 | 57–72 | any | 2227 |

The last column concerns the weighted comparison only. For the
other finite orders the corresponding minimum integer gaps are
1, 4, 8 and 12. These are partial restrictions. They do not by
themselves close any population.

In particular, a longer primary path of length $l\ge43$ at 61
cannot have a sum in $[58,3(l-1)-58]$. At 62 the analogous
interval for $l\ge44$ is $[57,3(l-1)-57]$. A window starting
at rank $i$ subtracts $3i$ from the sum. The translated
intervals overlap. This uses the group relation even if the
particular triple witnessing it falls outside a window.

## Triple counts

By the [previous comparison](crown61.md) a violation has $H=591$
or $611$ exact triples respectively, $f=n-4$ ordinary lines
and no higher line. Let $k=n-s$. Let $T$ count selected triples
and $B$ the triples with exactly two selected members. The
remaining $H-T-B-G$ triples use one outside pair each. Hence
$$
 B\ge H-T-\binom{k}{2}+2G .
$$
Use the maximum of this and the [selection demand](lists60.md)
$$
 \max\left\{\binom{s}{2}-3T-f+[2\mid n]\lceil k/2\rceil,
 \left\lceil\frac{\binom{s}{2}-3T+k(s+1-k)-f}{3}\right\rceil\right\}.
$$

The restriction in the first row applies, for example, when a
second integral cubic has either of these models.

* A path of length $l\ge25$ with rank sum in $[34,3(l-1)-34]$.
  Reduce to a window of 25 by the same translation, then reflect
  to 34, 35 or 36.
* A full oval of order $N$ and $x$ consecutive pseudoline
  positions, with $10\le x\le N$ and $25\le N+x\le29$.
  Use just the triples with two oval positions. For oval ranks
  $i<j$ impose the pseudoline rank $e-i-j\bmod N$ when it is
  below $x$. Translating oval ranks suffices to take $e=0,1$.

Indeed at most nine of the secondary points are on the primary
by Bézout. In each of these models at least four of the displayed
triples survive **any** nine deletions. To verify, order the
remaining candidate vertices by their numbers of incident
surviving triples. With $h$ deletions left, at most the sum of
the largest $h$ counts can be lost. If this bound is insufficient,
branch on the first vertex deleted in this order and recompute.
For the particular secondary path of length 28 and sum 39 the
same test gives at least ten surviving triples. Against 41 primary
ranks with sum 60 this alone is enough. The primary has at least
200 triples, and the cross pairs require at least
$\lceil(41\cdot20-57)/2\rceil=382$ mixed triples, leaving at most
nine exterior triples.

## Prices on the two lists

Reflect to $t\le3S/2$, set $c=t-S$, $d=S-c$, and let $q$ be
the step order. First suppose $q>3S-t$ or infinite. Compute $T$
by counting triples of distinct ranks of sum $t$. Pay once for
each possible tangent $0\le t-2i\le S$ with $3i\ne t$. On the
other pairs use the [two-list calculation](lists60.md#weights-on-the-two-lists)
with span $S$ in place of 41 and multiplier $k$ in place of 18.
The [fees](chords61.csv) index the pairs in the same order,
starting with zero, low list before high, in units of $1/10000$.

For each $g=0,\ldots,d$ use the maximum residual weight over a
single list (at most $\lfloor(2d+1)/5\rfloor$ unweighted), two
separate chains, and a common chain with at most three middle
drops of two and six of three. In rows allowing $m>s$ include
the smooth spare option. It can use one level from each side
only when their indices $u,v$ have $S+u+v\ge q>S+d$. Add the
fees once over all $k$ points. In the first row the nontangent
upper bound is strictly below 186. In the other rows compare
to the demand less tangents directly.

## Smaller finite orders

For $q\le3S-t$ use the [order lower bound](twopath65.md#selections-and-order)
and count all triples modulo $q$. Require $6T\le n(n-1)+f-3m(n-m)$
by applying the cross-pair count to the full primary. The surviving
orders satisfy $S<q<2S$, so the real period in step units equals
$q$. Use the [three-arc calculation](chains64.md#small-orders)
including tangencies at each of the $n-m$ exterior points. Add
the largest $m-s$ multiplicities of unselected completion residues.

There is one exception to this procedure, at $s=41$ and $q\ge59$.
Now the demand with $G\ge4$ less the actual number of possible
tangent pairs modulo $q$ is at least 186. Use the same weighted
lists at $g=d$. Indeed any nontangent exact pair must still be
in the low or high list. Its level $b$ satisfies $b<q-S$, since
otherwise the third point is selected. In the separate-interval
description the third entry $b-(q-S)$ is strictly negative,
and replacing it by $b-d-1/2$ preserves the order and all
comparisons. In the common-interval description all actual
pairs use the integer lifts of the [segment proof](segment.md).
The available subset only decreases. The common-interval
short-gap bounds apply since the steps are small compared
to the order. This is the [integral-period argument](arc65.md#finite-orders-with-several-sums)
with the fees retained. There are no smooth spares here.

The [direct check](chords61.py) and [reverse check](audit_chords61.py)
verify all 496 choices of size, sum and width, and the relevant
finite orders. The latter reconstructs the pairs by completion,
uses the reverse arc recurrence, and checks the secondary models
by binary include-or-keep branching. The arithmetic assumes the
geometric results cited above.

## Charging endpoints and pair sums

For a primary consisting of one path, two stronger restrictions
follow. The [single-list prices](singles61.csv) use units of
$1/100000$ and imply the following additional exclusions.

| $n$ | $m=s$ | Sums excluded | Required $G$ | Least weighted gap |
|---:|---:|---:|---:|---:|
| 61 | 41 | 55–65 | at least 3 | $4421/100000$ |
| 62 | 43 | 54–59 and 67–72 | any | $5610/100000$ |

The first row applies already to a secondary path of length
$l\ge24$ with a sum in $[33,3(l-1)-33]$, or to the split models
above with total size down to 24. At 24 test sums 33 and 34 up
to reflection, or both oval shifts with $x=10,11,12$. The same
nine-deletion check gives three surviving triples.

In a list of width $w$ at one off-curve point, different
nontangent pairs have disjoint endpoints and distinct sums.
A shared sum fixes the third smooth point and hence the line
through it and the off-curve point. This uses $q>S$.
For $r$ pairs we have
$$
 r(2r-1)\le r(w-1)-\binom r2
 \quad\Longrightarrow\quad r\le R=\lfloor(2w+1)/5\rfloor .
$$

Continue charging fees once per pair across all outsiders.
To bound **residual** weights when at most one list occurs, read
the low or high column of the table. Its positions $0,\ldots,d-1$
give endpoint prices $a_i$, positions $d,\ldots,2d-1$ sum
prices $b_i$, and slot $2d$ gives $z$. Absent prices are zero.
With residual weights $v_{ij}$ take
$$
 \sum_i(a_i+b_i)+R\max\{z,\max_{ij}(v_{ij}-a_i-a_j-b_{i+j})\}.
$$
The two sums pay for distinct resources within this pencil.
These prices are local to the single-list comparison. Continue
using the original residual weights for the separate and common
chains. This includes exterior points with marks on both lists.
For a singular point of the cubic the bound is automatic since
it cannot be on a secant of two smooth points.

The order column is zero in the large-order calculation. For
smaller orders first try the unweighted three-arc test with all
tangencies. When this does not suffice, omit levels $b\ge q-S$
before indexing the remaining pairs. Use $g=d$ as above.
The [integer replay](singles61.py) checks 356 weighted instances
in both directions, recomputing the pairs by completion.

## No full path of 43 at 62

Suppose all 43 smooth originals on the primary form an actual
path. The two tables together exclude sums 54 through 72.
The [occupied gaps](fan-labels.md) preclude centres of another
step. Thus every contributing class uses three ranks of this
path with one literal sum. No formal sum would give zero internal
triples, impossible by the demand for $B$. The order exceeds
43, since a closed 43-circle exceeds the nominal limit 231.

For each $44\le q\le127$ and residue, count all triples on the
43 ranks, retaining totals at most 231. Order 127 represents
every single literal sum. Omit residues admitting a sum in the
excluded interval. For each remaining sum count strictly
increasing triples of interior ranks with both gaps at least
three. Ignoring domains with fewer than 21 sites, the sum of
these sizes is at most 145. Reflection reduces the individual
projection interval checks to sums at most 53. Each yields
$6v-12j+66\le324$.

Use the [six-unit rates](six62.md) at 52 and 54 with at most
six marks on the primary. A single piece costs at most 331 and
$633/2$ respectively by the grid bound and the preceding
inequality. For several pieces partition at most 145 sites
into parts of size at least 21, imposing the grid width
$\lceil\sqrt{12v-3}\rceil$ raised to 18 at 21. The ceilings
are 335 and $633/2$.

At secondary sizes through 26 the [prefix test](tiers61.md)
with blocks 43 and 19 gives 33 at 54. At 27 or 28 the third
size is at most $62+27-43-27=19$, and the
[secondary bounds](gaps62.md#secondary-bounds) give at most
76 at 52. Larger sizes violate Bézout. Both comparisons suffice,
$$
 633/2+33<388<D_{54},\qquad 335+76<434<D_{52}.
$$
The [split and class tests](split43.md) handle the other models
at this population.
