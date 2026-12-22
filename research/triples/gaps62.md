# An interior flex can pay for only one mark

Under the [frontier hypotheses](frontier60.md) the largest smooth
population at 62 cannot be 42. Suppose it were. There would be
611 triples, 58 ordinary lines and no high line. Use the
[six-unit prices](six62.md) with demands
$$
 D_{52}=434+4655/7341,\qquad D_{54}=388+21082/199471 .
$$
The following improvement concerns the split model with a full
oval and a path on the other component.

## Two marks at the same gap

Use the [flex assignment](polyfan_flex.md#the-flex-attached-to-a-mark)
and its letters. The pivot is $x$, the ordinary tangent vertex is
$X$, the neighbour on the other side is $Z$, and $XBZ$ is a
triangle. The supports of $B$ correspond to $d=x-h,e,e+h$.
Here $x,d$ are on the path and $e,e+h$ on the oval. The step
orientation is chosen separately for each mark. The assigned
flex $f$ is in $[d,x]$.

Suppose $f$ is strictly inside this gap and two marks use it.
By uniqueness for an ordered gap they must have opposite pivots
$x,d$. In both assignments $Z$ is the same vertex, the
intersection of the supports of $x,d$. At $d$ the second
assignment requires an ordinary neighbour of $Z$ on the
exterior side of the projected path component, since $Z$ is an
extreme in that projection. But the first triangle already puts
the regular vertex $B$ next to $Z$ on the support of $d$.
This neighbour must be on the very same side. Indeed the
two component images in the pencil at $d$ are disjoint
intervals, and $B$ belongs to the oval image. The other way
out of $Z$ traverses another occupied direction of the path
component before reaching the oval. The consecutive list at
the second pivot provides at least three other partners there,
with at most two per direction. This proves the contradiction.
The argument uses distinct components. We keep the previous
bound at an occupied endpoint.

For a split at 42 let $l$ be the path length and $N=42-l$.
The primary nominal count is at most $1320/6=220$. An occupied
flex on the path gives a residue for the sum of three path
ranks modulo $N$, since $3f=\kappa$. Minimize the number of
triples of distinct path ranks over **all** residues and the
mixed count separately over both shift parities.

| $l$ | $N$ | Mixed minimum | Additional path triples |
|---:|---:|---:|---:|
| 17 | 25 | 204 | 22 |
| 18 | 24 | 207 | 30 |
| 19 | 23 | 209 | 40 |
| 20 | 22 | 210 | 51 |
| 21 | 21 | 210 | 63 |

Each sum exceeds 220, so every mark uses an interior flex.
Its pivot has rank from 2 to $l-3$ by the consecutive list.
The eligible flex interval has length $l-3$. For $l=17,18$
this is below $2N/3$. Allow two marks there and three on the
other rows. There are at most three real flexes.

## Primary bounds

Let $a\le29$ be the second size, taking zero when absent. Write
$d,e$ for the [exclusive degrees](tiers61.md) on the two curves.

| Price | Condition | Nominal ceiling | Amount including marks |
|---:|---|---:|---:|
| 52 | $d\le403$ | 194 | 340 |
| 52 | $d\le444$ | 208 | 351 |
| 52 | All | 220 | 367 |
| 54 | All | 220 | 350.5 |

Deletion of at most nine points loses at most 180 degrees.
For one piece apply the [projection interval and pivot
tests](tiers61.md#one-piece). At full length 42 reflect the
path sum $t$ to $t\le61$. Use 340 for $t<54$ or split path
length below 14, 351 for $54\le t\le55$ or length 14, and
367 otherwise. The amount at 54 is smaller by $(j-9)/2$.
Test the degree thresholds by deleting the nine largest degrees
of the mandatory triples. This is needed only above unmarked
amount 324 at 48. Below or at that amount the grid bound alone
gives 340.

Shorter paths and splits fit the [size-41 bound](six62.md)
of 346 at 52. Check that the size-41 exceptions above 324
require degree above 403. Two distinct paths with one repeated
fit 324 before marks at 48 even at length 42. Three distinct
paths have at most 108 sites by the interior rank counts and
cannot carry a mark. A circle has order at most 32. The
complete mixed pair is excluded by the [pair test](path-bounds.md).

For several pieces use the single-class ceiling 153 and
two-class cutoff 178. At three or more classes at most
$220-3\cdot19=163$ sites fit. At more than 153 sites charge
expansion separately on two nonempty groups of classes,
minimizing over their sizes, each at least 21. With just
two pieces use their actual sizes. Merging classes cannot
increase the grid expansion cost. For each individual piece
apply the grid width, raised to 18 at size 21, and these
additional lower bounds from projection intervals.

| Sites at least | 119 | 124 | 128 | 132 | 136 |
|---:|---:|---:|---:|---:|---:|
| Chains at least | 39 | 40 | 41 | 42 | 43 |

The width scan includes padded rank domains for concatenated
paths. A circle cannot reach 119 sites. Sum the resulting
prices with at most six marks across the entire partition.

## Secondary bounds

For $a\le26$ use 54 and the [small prices](tiers61.md#other-secondary-sizes)
with the same two-class cutoffs at 62. The prefix test with
blocks 42 and 20 gives at most 36. A nonfull 27 costs at most
37.5 and leaves at most 20 on a third curve. Thus
$350.5+37.5=388$ suffices.

For a full 27 or $a=28,29$, no third curve reaches 21. Use 52.
With $k$ shared points, $x=42-k,y=a-k,z=20-a+k$ require
$$
 2(d+e)\le41x+(a-1)y+58-(x-z)y .
$$
The secondary costs at most 67 apart from the following cases.

* A piece on a circle of order 27 or 28 costs at most 76.
  A 27-circle supplies at least 12 degrees at each of at
  least 18 exclusive points. A 28-circle supplies at least
  $3\cdot117-9\cdot13$ exclusive degrees within that circle.
  Thus $e\ge216$ and $d\le444$.
* A 29-circle costs at most 91. Here $e\ge3\cdot126-9\cdot14=252$,
  so $d\le403$.

For circles through 26, then 27, 28 and 29, convert the
unmarked bounds 36, 54, 66 and 84 with mark limits 6, 6,
3 and 4 respectively. A complete pair on 28 fits 67 by its
unmarked price at 52. For other single pieces use actual
intervals at 28 and 29 and padding at 27. With two paths of
lengths $r,s$ and the first repeated, the only boxes needing
a restriction have $17\le r\le20$ and $s\le12$. As in the
[31-point test](tiers61.md#one-piece) the pivot ranks have
one parity and span at most six, with room for two flexes.
Four marks would require two pivots at each flex, two apart,
so the flexes would be at most four apart, less than
$(r-1)/3$. Allow three marks. Three distinct paths give at
most 44 sites without marks.

With several pieces use the two-class cutoff 66 and grid
prices. Through 66 sites the cost is at most 67. Above 66
either there is a circle of order at least 28 or there are
at least three classes, requiring at least $67+57=124$
triples and thus $e\ge3\cdot124-9\cdot14$. Through 70 sites
use 76. Above 70 only a 29-circle fits, with at most 77 sites
and four marks. The final comparisons are
$$
 \max(367+67,\ 351+76,\ 340+91)=434<D_{52}.
$$

The [direct check](gaps62.py) scans the full models. The
[alternate check](audit_gaps62.py) uses all residues, flex
phases between endpoints, reflected intervals and forward
partitions. Both take the geometry above as input.
