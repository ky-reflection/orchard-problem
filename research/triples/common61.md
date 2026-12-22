# Accounting for the nine common originals at 40 of 61

Under the [frontier hypotheses](frontier60.md) suppose a
violation has largest smooth population 40. It has 591 triples,
57 ordinary lines and no high line. Let $a\le30$ be the second
size, zero if absent. Write $u,w$ for the two internal triple
counts, $d,e$ for the [exclusive degree sums](tiers61.md).
The primary has $u\le199$. With $k$ shared originals put
$x=40-k$, $y=a-k$, $z=21-a+k$. Then
$$
 2(d+e)\le39x+(a-1)y+57-(x-z)y .
$$

## A second bound at equality of the population sum

For $a=30$ the common set $H$ has nine members, the exclusive
sets $X,Y$ have 31 and 21, and there are no further originals.
Let $g$ count the triples within $H$. In addition to $d+e\le612$
we have
$$
 (d-u+g)+(e-w)\le318. \tag{1}
$$

Indeed let $A$ count the triples with two points of one
exclusive set and one of the other. Let $B$ count the triples
meeting all three sets. Then $591=u+w-g+A+B$.
A triple counted by $A$ uses two exclusive cross pairs and
one counted by $B$ uses one. Write $C$ for the ordinary cross
pairs, so $651=2A+B+C$.

For a direct deficit count start with the
[exclusive bound](polyfan_rim.md#a-cut-on-the-exclusive-points).
There are $31\cdot39+21\cdot29-2(d+e)$ unused ordered pairs
from an exclusive point to its own smooth set. After adding
57 and subtracting 651 the remainder is $1224-2(d+e)$.
Each triple counted in $B$ leaves one unused payment. Each
ordinary pair from an exclusive point to $H$ leaves two, and
each ordinary pair in $H$ leaves one.

Count the incidences from $H$ to exclusive points still free
after accounting for both sets' internal triples. Let $L$
be this count and $I$ the ordinary pairs within $H$. The
remainder above is at least $L/2+I$, since $L$ counts two per
triple in $B$ and one per ordinary pair between $H$ and an
exclusive set. Internal degrees at $H$ sum to $3u+3w-d-e$
over the two curves. Among pairs within $H$ their triples
use $36-I+3g$ pairs counting multiplicity. Thus
$$
 L/2+I=9\cdot52/2-(3u+3w-d-e)+36+3g .
$$
Rearranging gives (1).

## Prices and small secondaries

Use [the ordinary neighbour test](turn61.md), with the two
following rates.

| $P$ | Per mark | Demand | Second size |
|---:|---:|---:|---|
| 51 | $17/4$ | $32087745/86216$ | through 27 |
| 52 | 6 | $373+3463/4894$ | 28–30 |

For the [new column](common61.csv) use the [small-piece
test](six62.md). Through 21 sites on widths 10 through 17
one mark costs at most $17/4$ against an unmarked deficit
of at least that much whenever the grid and the degree test
allow it. Equivalently, compare to the test at 52 for pieces
with at least two marks, since the width saving is at most
two. With one mark and a negative unmarked amount at 48
the deficit is at least six. For nonnegative unmarked amount
at 48 the grid and the small-piece test at 52 force at least
six units of width loss there if a mark occurs, hence at least
$18/4$ at 51. The same width argument works with no marks.
At width 18 and above use the formula directly through 20
sites. Thus each positive piece has at least 21 sites, with
at least 18 chains at 21. The individual ear and polygon
checks apply since $17/4<6$.

The secondary prices below are in **quarters**, including marks.
The second column applies unless the whole support is a circle.

| Size | Other | Full |
|---:|---:|---:|
| 21 | 0 | 0 |
| 22 | 7 | 21 |
| 23 | 28 | 56 |
| 24 | 63 | 87 |
| 25 | 94 | 122 |
| 26 | 129 | 153 |
| 27 | 244 | 276 |

Use the [interval, mixed-strip and several-piece tests](tiers61.md#other-secondary-sizes)
with the same two-class cutoffs. At orders $N=10,\ldots,13$
the mixed width cutoff is $9+\lfloor(24V-66)/51\rfloor$,
$V=N(N-5)/2$. The prefix test on blocks 40 and 21, with
the [full-circle correction](small64.md#packing), gives 241
quarters for $a\le26$. At 27 no third population exceeds 21.

## The primary

The amounts at 52, including marks, satisfy the following
bounds. At 51 use 311 in general and 299 if $d\le399$.

| Condition | Nominal limit | Amount at 52 |
|---|---:|---:|
| $d\le333$ | 168 | 265 |
| $d\le361$ | 177 | 282 |
| $d\le399$ | 190 | 288 |
| All | 199 | 304 |

Use the [interval and mark checks](gaps62.md#primary-bounds).
For a full path reflect the sum to $t\le58$. Allow 288
through 53, 290 at 54, and 304 above. For a full split with
path length $l$ allow 304 at 15–18 and 288 otherwise. For
$l\ge16$ there is no path sum modulo $40-l$ since the mixed
and path minima together exceed 199. At $l=16,17$ the flex
interval has length $l-3<2(40-l)/3$. Thus [the interior
flex test](gaps62.md#two-marks-at-the-same-gap) allows two
marks there and three for larger $l$. Check the degrees by
deleting nine largest degrees whenever the unmarked amount
at 48 exceeds 240. For shorter paths and splits reuse the
[39-point calculation](tiers61.md), checking that amounts
above 246 before marks at 48 require $d>333$.

For two distinct paths of total length 40 or 30 let $r$ be
the repeated length, $s$ the other. Pivots have one parity
and span at most $D=2\lfloor(s-5)/2\rfloor$. When the crude
bound fails, $3(D+2)<2(r-1)$, allowing at most two flexes.
A pair at one flex requires pivots two apart with the flex
between. Thus three marks require $3D>r-1$ and four require
$3(D-2)>r-1$. Test degree-five sites and omissions as usual.
Three distinct paths permit no mark and have at most 96 sites
at 40 and 48 at 30. The resulting ceilings at 52 are 265
and 69 respectively for either path pattern.

A circle has at most 32 points. For the complete mixed pair
use the [interrupted oval](oval68.md) with unmarked limits
278 at 51 and 268 at 52. Such a pair has $d>399$ here.
In fact its 190 mixed triples give degree 19 on the oval and
at most 10 on the pseudoline. At most eight deletions leave
at least 418. For nine use the component test below.

For the multiple-piece calculation take the [dense cutoff](fan-labels-dense.md)
156 and the single-class size 136. At least three classes
have at most $199-57=142$ sites. Use separate expansion costs
above 136 as at 42. The projection scan gives the following
width bounds, including padding for shorter models.

| Sites at least | 100 | 102 | 107 | 111 | 115 | 119 | 122 | 125 | 128 | 130 | 132 | 134 | 135 | 136 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Chains at least | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 |

Several pieces cost at most 299 at 52 and at most 288 when
$u\le194$. For 51 sum directly on partitions. For individual
pieces test all mark counts from zero through six and all
chain counts from the displayed or grid minimum, imposing
the applicable bound at 52.

For $a\le27$ a full 27 has $e\ge216$ and hence $d\le399$.
The comparison at 51 is
$$
 \max(311+241/4,311+61,299+69)=372<32087745/86216 .
$$

## Larger secondaries

At 28–30 there is no third population above 20. Use 52.
At 28–29 keep the [bounds at 42](gaps62.md#secondary-bounds)
since the nominal bounds at 61 are smaller. Through length 29
a single noncircle piece fits 67. At full length 30 allow 69
except for paths at reflected sum 40 (71) and 41–43 (83),
and splits at path lengths 10 (72) and 11–13 (80).
A complete mixed pair at 30 fits $38+36=74$.

For several pieces at 30 use the two-class cutoff 73 and
at most $136-57=79$ sites for three or more classes. A
single class has at most 66 sites unless there is a circle
of order at least 28. Through 66 sites the total fits 69.
For two classes with higher price and size above 66 use
separate expansion costs, giving $w\ge114$. At least three
classes above this size need $w\ge124$. The total through
73 sites, or 79 with at least three pieces, fits 85.

For a circle of order 27, 28, 29 or 30 use at most 76, 76,
91 or 108 respectively, also for several pieces within the
class. For order 30 convert the unmarked 108 at 48 with at
most three marks. Orders 27–28 give $e\ge216$, order 29
gives $e\ge252$, order 30 gives $e\ge279$. These force
$d\le399,361,333$ respectively. Also $w\ge114$ at 30 implies
$e\ge216$. Thus the bounds $288+85,282+91,265+108$ suffice.

## The remaining two large pieces

It suffices to consider $a=30$ with primary amount above 290
and secondary amount above 69, since $290+83$ and $304+69$
both fit 373. Here $d+e\le612$.

**Component test.** On a split or complete pair the nine
common originals contain an odd number of pseudoline points
by the [divisor sum](nine.md#the-sum-at-a-complete-intersection).
Modulo the step subgroup denote the path and oval classes by
$P,Q$. Then $P+2Q=\kappa$. A single pseudoline point among
the nine implies $P+8Q=3\kappa$, hence $3P=\kappa$.
Therefore when there is no path sum there must be at least
three pseudoline points. For complete pairs at 40 and 30
the closed case exceeds the nominal limit. Thus $d\ge426$
and $e\ge207$ respectively for these pairs.

For each full split take the actual mixed triples and every
possible path residue, including absence. For each odd number
of pseudoline deletions remove the largest degrees separately
from each component, using the preceding restriction. For
a full path of sum $t$ test every step order $q$ from one
above the length $m$ through $3(m-1)-t$, with $t$ reflected.
Compute all triples modulo the order. For the common ranks
$I$ require $\sum I=3t\bmod q$. For larger orders or no
period there is only one literal sum. Require the absolute
difference to be zero or greater than $3(m-1)-t$.

The resulting tests use only $d\le417$ on a primary path
and $e\le204$ on a secondary path. To see the order of
application, any expensive primary has $d>399$, so a secondary
above 69 with $w\ge111$ has $e\ge207$. For $w\le110$ the
secondary path and split enumeration gives $e\ge195$ (larger
values than 204 already suffice for this step). Thus $d\le417$
in either case. The primary enumeration now gives $d\ge408$,
including several pieces since $u\ge195$ then gives $d\ge414$.
Hence $e\le204$ and $w\le110$.

| Model | Lower degree | Additional bound |
|---|---:|---|
| Primary path 55–58 | 408 | $d-u+g\ge225$ |
| Primary split 15–18 | 414 | $d-u\ge225$ |
| Secondary path 40–43 | 195 | $e-w\ge94$, $e\ge201$ above 40 |
| Secondary split 10–13 | 195 | $e-w\ge94$, $e\ge201$ above 10 |

The two single pieces violate (1) since $225+94>318$.
For several primary pieces the secondary cannot have $e\ge201$.
This leaves at most $299+72=371$. Hence every total at 52
is at most 373.

The [main check](common61.py) uses degree-ordered deletion
and integer price comparisons. The [replay](audit_common61.py)
uses a suffix table indexed by rank sum and cardinality,
reflected intervals and oriented local inequalities. These
calculations rely on the stated geometric inputs.
