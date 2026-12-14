# A common set of G stars at (61,24)

Use the [frontier hypotheses](frontier60.md) with $n=61$ and maximum
smooth population $m=24$. Assume a violation. By the
[eight-point calculation](compact60.md#a-necessary-condition-at-61)
there is no line with four or more originals. At the initial prices
$P=54,\lambda=5/2$ there are at least five contributing full
24-circles of type zero. Here a *contributing* row has a piece with
positive signed allowance, counting only the marks still due. Use
these same pieces throughout. Each such row has only one positive
piece, with $30\le v\le57$ sites and $j\ge19$ chains.

We first show there are exactly five contributing full circles.
Changing the prices then makes their combined allowance too small.

## Which triples must occur?

Normalize each type-zero circle to $\mathbb Z/24$ with collinear
sum zero. Its step is one. At a [mark](polyfan_flex.md#the-step-on-an-integral-cubic)
the pivot $x$ and tangent point $e$ satisfy $x+2e=0$ modulo 24,
and there is a flex within one step of $x$. Thus $x$ is even and
$3x$ is within three of a multiple of 24. This forces
$x\in\{0,8,16\}$ and $e=x+12$ since $e\ne x$. The marked site
is the triple $\{x,e-2,e+2\}$. There are only three possible sites,
each payable at most once by the retained degree-five rule.

Enumerate all triples of sum zero with cyclic gaps at least three.
Use the [circle labels](fan-labels.md#integer-labels-away-from-a-pair-of-circles)
in unit coordinates. For an entry $x$ let $d$ be the outgoing gap
minus the incoming gap. Its coordinate is $d/3$ at colour
$(3x+d)/24\bmod 3$.

For every box of three projection intervals, let $V$ be its number
of sites and $J$ the sum of the three interval lengths, counting
both endpoints. The actual projection intervals of a connected
piece give $J\le j$. Keep $V\ge30$ and
$$
  24V-54(J-9)-168+30>0.
$$
The left side never exceeds 54, hence an extra chain would already
give zero or less. With $j=J$ try all $v$-subsets that can still be
positive. The degree sum using all unit edges must equal $6v-2J$.
Indeed each coordinate line has at least one chain, so even all
unit edges give at most this sum, and the retained edges need
exactly this many incidences.

For the number $s$ of possible marked sites present, keep
$24v-54(J-9)-168+10s>0$. Even without requiring degree five
at those sites, the 16 remaining sets all contain the same
**19 triples**, precisely the triples of sum zero whose three
cyclic gaps are between 4 and 12 inclusive. Call this set $H$.

Every site in $H$ is a retained G vertex. A triple cannot belong
to $H$ on both of two distinct contributing type-zero circles.
It would be the same vertex of the arrangement, with the same
[six surrounding supports](fan-labels.md) in addition to its own
three. All nine distinct originals would be smooth on both cubics,
contrary to the nine-point test.

## Comparing pencils at shared points

For a shared set of size $k=7$ or $8$, write $T$ for its number of
internal triples and $B$ for the number of its pairs tangent on the
circle in question. A bijection of the two shared sets must preserve
the internal triples in both directions. Every other pair must be
tangent on at least one circle. Otherwise its two completions
outside the shared set would be distinct originals on the same
line, giving a high line. In particular
$$
  3T+B_1+B_2\ge\binom k2,\qquad
  3T+B_i\ge\binom k2-k,
$$
since each shared point has at most one tangent. These tests concern
the full intersection of the two smooth populations.

At a shared pivot $x$ on a type-zero circle the involution is
$y\mapsto-x-y$. By [projection on a preserved circle](fan-labels.md#an-occupied-gap-determines-the-step)
the pencil directions are ordered on an interval by folded
distance from the fixed point $-x/2$. In double units use
$$
  d=(x+2y)\bmod48,\qquad \min(d,48-d).
$$
Choosing the other fixed point reverses the list. Equal entries
are one direction, precisely the partners in an internal triple
through $x$. On the two circles the orders of the distinct shared
directions must agree cyclically up to reversal. We allow the
reversal to be chosen independently at each pivot. In increasing
order on the first side, the ranks on the second must have a single
cyclic rise or a single cyclic fall when there are at least four.

Enumerate unordered pairs of type-zero subsets with repetition,
testing all bijections that preserve triple degrees, triples and
the pair condition. The counts are before quotienting by circle
symmetries.

| $k$ | Bijections | Also pass all pencil orders | Also avoid simultaneous membership in $H$ |
|---:|---:|---:|---:|
| 8 | 132 | 48 | 0 |
| 7 | 642 | 84 | 18 |

On either side the surviving seven-sets, up to translation by a
multiple of eight and reflection, are
$\{-3,-2,-1,0,1,2,3\}$ and $\{0,3,6,9,15,18,21\}$.
They all avoid the three antipodes $D=\{4,12,20\}$ of the flexes.

For a mixed pair sharing seven points, the type-zero side cannot
contain **all** of $D$. Among the seven-sets containing $D$ with
$3T+B\ge14$, one has $T=4$ and $B\le4$. At sum one the same
score filter and $T=4$ give $B\le4$ as well. This gives at most
20 toward the required 21.

## Why six circles are impossible

Choose any six contributing full circles including five of type
zero, if possible. The earlier eight-point test and the new
calculation bound every pairwise intersection by seven. For
point loads $r_i$ on the six circles,
$$
 \sum r_i=144,\qquad
 39+3\cdot22\le\sum\binom{r_i}2\le7\binom62=105.
$$
The lower bound is attained only at 39 loads of two and 22 of
three, by balancing. Thus every point occurs at least twice and
every pair meets in seven. Fix a type-zero circle. None of the
other type-zero circles covers any of its three antipodes, and
the one possible type-one circle cannot cover all three.
This contradiction leaves exactly five contributing full circles,
all of type zero.

## Changing the price

Use $P=595/11$ and $2\lambda=19/4$ in the
[rim calculation](compact60.md#local-charges-and-marks). The
[price column](order61.csv) joins those two fractions by a slash.
Its common denominator is 172832 with $(X,E,A)$ numerators
$(-183536,2858232,6838648)$. The ear surpluses are still at
least $5/2$. Increasing $P$ and decreasing $\lambda$ cannot
create a new positive piece. For a previously positive piece
with $s$ marks the new signed allowance in quarter units is
$$
  24v-\frac{595}{11}(j-9)-168+\frac{19}{2}s.
$$

* For the five full circles the enumeration above bounds this
  quantity by $603/22$ apiece.
* Every other piece had at most half a unit. Check $30\le v\le57$,
  $19\le j\le32$, $0\le s\le6$ with
  $24v-54(j-9)-168+10s\le2$. The new amount is always nonpositive.
  For $j\ge33$ even the old upper bound is nonpositive.

The demand at $f=57$ is
$$
  3546-57X-216E=\frac{371607}{10802}
  =5\cdot\frac{603}{88}+\frac{6063}{43208}.
$$
The positive difference excludes $(61,24)$ under the stated inputs.

## Replay

[order61.py](order61.py) includes the earlier necessary condition,
the box and bijection tests and the exact price check.
[audit_order61.py](audit_order61.py) instead peels extreme rows
from the gap model, recovers the original indices from each label,
and checks actual degree five for potential marks. It finds ten
sets with the same intersection. It counts subset sums directly,
reduces by circle symmetries, permutes blocks of equal degree and
compares rotations of direction lists. The
[orientation audit](polyfan_side_audit.py) separately checks 85,674
local comparisons and 3,310 high-line comparisons for this column.
All three are included in [the frontier replay](verify_frontier60.py).

## A restriction at (62,25)

This necessary condition precedes the [boundary exclusion](boundary60.md).
Under the same
hypotheses with $n=62,m=25$, a violation requires at least four
contributing nonfull rows of size 25 at the new price. Here full
means that the positive piece uses a closed single circle of the
entire smooth support size.

First bound the 25-rows. Write $u=24v-54(j-9)-168$. The
[box check](compact60.py) and [alternative replay](audit_compact60.py)
give $u\le24$ for $v\ge30$. At the initial price the nonfull
bound is $u+10s\le44$ as at $(60,25)$. On a full 25-circle
normalize the sum to zero since 3 is invertible modulo 25. A mark
requires $x+2e=0$ modulo 25 with $3x$ within three of a multiple
of 25. Also $x$ differs from $e,e\pm1$. This leaves only
$$
 (x,e)=(1,12),(8,21),(17,4),(24,13).
$$
Thus at most four sites can be marked. This gives $u+10s\le52$
when $u\le12$. For $u>12$ the full-box degree-five test gives the
same bound. Any omission or extra chain drops $u$ to zero or below.

As $u$ is a multiple of six, these bounds imply $u+6s\le36$
for all 25-rows. At $P=54,\lambda=3/2$ use at most 9 units per
25-row and the previous 4.5 per smaller row. There are at most
21 contributing rows, and fourteen of size 25 would require
$L(62,350)=820>9\binom{14}2$. Thus the sum is at most
$13\cdot9+8\cdot4.5=153$. The demand $4149/73$ plus the verified
high-line saving of 100 exceeds 153. There is no high line.

Apply the nine-point test and use the score $3T+2B$ as in the
[eight-point test](compact60.md#meeting-in-eight-points).
On a full 25-circle the maximum scores for seven and eight
points are 20 and 26, respectively. The same maxima hold on a
full 26-circle. In particular two full 25-circles meet in at
most six points. On a shared eight-set of a 24- and a 25-circle
the 24-side would have to score at least 30. This forces seven
triples, impossible on the 25-side by enumeration of scores at
least 21. Hence the intersection has size at most seven.

At the new price all contributing 24-rows are full by the
conversion above, and each costs at most $603/88$. Indeed a
type-one row has initial allowance at most 1.5 and can only
decrease. The full 24-pair tests still apply since the original
positive piece persists at the initial price and the tests use
only the pair and the absence of high lines. Let $b$ count all
contributing full rows and $a$ those of size 25. We have
$$
 b\le6,\quad a\le4,\quad b=6\implies a\le1
$$
by $L(62,168)>7\binom72$, $L(62,125)>6\binom52$ and
$L(62,146)>7\binom62$, respectively.

Since $j\ge19$, the new quarter-unit allowance is at most
$u+19s/2-10/11$. Maximizing over the preceding integer bounds
gives at most $463/44$ units for a nonfull 25-row and $135/11$
for a full one. If there were at most three nonfull 25-rows,
the total would be at most
$$
 \max_{a,b}\left((b-a)\frac{603}{88}
          +a\frac{135}{11}+3\frac{463}{44}\right)
 =\frac{7701}{88}<\frac{482380}{5401},
$$
below the new demand. [support25.py](support25.py) checks these
comparisons in the frontier replay.
