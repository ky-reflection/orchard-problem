# Small supporting cubics at high boundary prices

Use the [frontier hypotheses](frontier60.md). Suppose the largest
smooth population $m$ is as in the table. Here it is useful to
price **all** contributing cubics together, without removing a
primary set. In particular the size restrictions in this note
do not follow just from a bound on secondary sizes.

| $n$ | $m$ | $P$ | $\lambda$ | Demand | First sum bound | Final sum bound |
|---:|---:|---:|---:|---:|---:|---:|
| 60 | 25 | 54 | 5/2 | $840957/6874$ | 172.5 | 122 |
| 62 | 24 | 54 | 3/2 | $4149/73$ | 94.5 | 49.5 |
| 64 | 26 | 56 | 5/2 | $95592/733$ | 178 | 125 |
| 65 | 26 | 58 | 3/2 | $4787/78$ | 60.5 | 36 |

## Local charges and marks

Write $p=P/4$. Use the [rim entries](polyfan_rim.md) with the
[integer prices](compact60.csv), indexed by $P$ and $2\lambda$.
The demand is $n(n-1)-2f-Xf-E(4f-12)$ with $f=n-4-2[3\mid n]$.
The calculation checks the actual integers by substitution.
For example the first column has denominator 109984 and
$(X,E,A)$ numerators $(-114808,1814752,4344368)$.
The support coefficient is zero in all four columns.

Use the [usual boundary deductions](polyfan_curve.md#changing-the-boundary-charges)
$1/2,(p-6)/2,p-7$ at runs of length three, four and five.
The corresponding ear surpluses in the first two cases are
$p-7.5$ and $(p-8)/2$, both at least $5/2$ for $p\ge13.5$.
At five use the opposite m11 payment at the column price.
Thus [the flex argument](polyfan_flex.md) leaves only retained
degree-five sites to pay, with at most six marks on a cubic.
The [size checks through seven](chords66.md#a-price-of-five-halves-per-mark)
still apply. Individual charges at boundary vertices before
spending surplus do not decrease. With no interior vertex and
$v\ge5$, $j=v+3\chi$ gives $6v-pv+(6p-42)\chi$, which for
$v\ge6$ is at most $30-6v$. At $v=5$ degree five is impossible
and individual charges pay six. The seven-site hexagon has no
retained degree-five site and still costs zero.

For $v\ge8$ the signed amount in quarter units is at most
$$
  24v-P(j-9)-168+4\lambda\min(6,n_5).
$$

### A positive piece needs at least 30 sites

For $8\le v<30$ use $P=54$ and allow up to three per surviving
mark in this calculation alone. The grid bound gives
$j\ge\lceil\sqrt{12v-3}\rceil$ and $j\ge21$ already suffices
to make the amount nonpositive. In the remaining cases enclose
the lifted piece in three integer intervals whose lengths sum
to $j$, extending any projection intervals if necessary.
A singleton coordinate projection would put the sites on a line
with $j\ge2v+1$, already harmless. For complete pairs $j<4N$
in the cases being tested, so the [lift](fan-labels.md#a-lift-for-two-circles)
applies there too.

Up to translation and permutation, enumerate these boxes, all
constant coordinate sums and all $v$-subsets. Use all possible
unit edges on each subset. If the degree sum is below $6v-2j$
the subset is impossible. Otherwise an excess $e$ in this sum
allows deletion of $e/2$ edges. At most $e$ additional sites can
then have degree five. With this allowance every amount is
nonpositive.

### One piece on each contributing cubic

The [class size bound](fan-labels.md) through support 26 is
at most 57 in the five ordinary models. Two positive pieces
cannot lie in one class. In different classes they require at
least $2(30+19+3)=104$ nominal triples by expansion, above the
all-smooth ceiling 100.

For a complete pair the mixed size is at most $N(N-5)/2$ with
$N\le13$. A positive piece needs $6v-12j+66\ge0$ since $j\ge19$
and the extra boundary cost is at least 15 at the lowest $P$.
Thus $j\le(v+11)/2<4N$ for the mixed sizes under consideration.
Use the [mixed strip](polyfan_flex.md#enumerating-the-coordinate-intervals)
with the first width at most $(j-1)/2$. No mixed piece survives.
A pseudoline circle alone has size at most 13.

## Upper bounds by support

Call a contributing row full if its positive piece uses a closed
single circle of its entire smooth support size. In each entry
below the first bound applies to all other rows of that size,
the second to full rows. Sizes below 24 contribute zero.

| $n$ | Size 24 | Size 25 | Size 26 |
|---:|---:|---:|---:|
| 60 | 1.5 / 7.5 | 11 / 15 | |
| 62 | 0 / 4.5 | | |
| 64 | 0 / 1.5 | 5 / 7 | 10 / 17 |
| 65 | 0 / 0 | 0 / 0 | 1.5 / 5.5 |

Intersect each [label domain](polyfan_flex_boxes.py) with three
coordinate intervals of total width $J$. The full box of $V$
sites at $j=J$ gives the largest unmarked amount. One extra
chain costs $P$ quarter units. Two omissions cost 48. Either
loss suffices even allowing six marks, whenever the resulting
size can reach 30. For the box and each one-site omission use
the degree sum $6v-2J$ and the actual number of degree-five
sites. Indeed each occupied coordinate value requires a chain,
so equality $j=J$ forces all possible unit edges and leaves no
empty levels. Loose boxes with a smaller true projection are
covered separately at their actual widths.

## Packing and the equality case at 60

There are at most $\lfloor n(n-1)/180\rfloor$ contributing
rows since each contains at least 30 distinct retained G sites
and a retained site has a unique component and cubic.
Order the rows by decreasing size, full rows first at a tie.
For each prefix of length $q$ and total size $H$, balancing
point loads gives the lower bound
$$
 L(n,H)=\sum_{i=0}^{H-1}\lfloor i/n\rfloor
$$
on the sum of pairwise intersections. Start with the upper
bound $9\binom q2$ and charge every row at the full rate.
The resulting first sum bounds in the opening table are below
demand plus 80. The [high-line test](marks66.md#forcing-two-full-circles-at-26)
is checked at each new price, reserving 80 units on any high
line. This excludes four collinear originals.

The [nine-point calculation](double68.md) including size 26
now shows that any two full rows meet in at most eight points.
For a prefix with $b$ full rows deduct $\binom b2$ from the
intersection upper bound and use the separate rates above.
Only one pattern still meets demand. At 60 it has one full 25,
eight other rows of size 25 and three full 24s. Its charge is
125.5 and
$$
 L(60,297)=588=9\binom{12}2-\binom42.
$$
Equality forces exactly three points of load four and 57 of
load five. The full 25 therefore has at least
$3\cdot3+22\cdot4=97$ meetings with the other rows, counted
with multiplicity. Its eight ordinary and three full partners
allow only $8\cdot9+3\cdot8=96$. This excludes the pattern.
The remaining bound is $122<840957/6874$, with gap $2329/6874$.

## Verification

[compact60.py](compact60.py) checks the local columns, small
subsets, projected boxes, high-line payments and decreasing
prefixes. [polyfan_side_audit.py](polyfan_side_audit.py)
replays the local inequalities in all orientations.
[audit_compact60.py](audit_compact60.py) uses the alternative
label generator, peels extreme rows, checks unit distances
and builds the packing bounds by forward iteration. At 60 it
also tests the remaining multiplicities by minimizing loads
inside and outside a fixed full set. For the last pattern the
other rows have 272 incidences, at most 96 inside this set.
Their minimum pair count is $L(25,96)+L(35,176)=493$, above
$9\binom{11}2-\binom32=492$. These finite checks are included
in [verify_frontier60.py](verify_frontier60.py). They assume the
geometric inputs of the frontier calculation.

## A necessary condition at 61

The [exclusion of $(61,24)$](order61.md) starts with a restriction verified by
[eight61.py](eight61.py). Use only rows contributing at $P=54$
and $\lambda=5/2$. A full 24-circle has a collinear sum modulo
24, equivalent by translation and reflection to 0 or 1. Call
these types zero and one. **Between five and ten contributing
circles must be of type zero.**

First exclude high lines at $P=54,\lambda=3/2$. At most 20 rows
contribute, each at most 4.5 by the same boxes as at 62, so the
sum is below $186/73+100$. The high-line payment at this column
is greater than 100. Hence the nine-point test applies.

### Meeting in eight points

Two full circles meet in at most seven points if at least one
is of type one. Indeed on an eight-subset with $T$ internal
triples and tangent count $B$ use the score $3T+2B$. For a
common eight-subset the same completion argument as at nine
points requires $3T+B_1+B_2\ge28$. In particular at least one
side scores 28 or more.

* At sum zero only three eight-subsets score at least 28.
  Each has seven triples. At sum one no eight-subset has seven
  or more triples, checked by retaining all scores at least 21.
  This excludes a mixed pair since the maximum at sum one is 28.
* At sum one the 15 subsets scoring 28 are the only possibilities
  on both sides. Equality requires disjoint tangent pairs.
  The triple-preserving bijection test with this restriction
  fails for every pair of the 15 subsets, including identical ones.

The bound of eight is retained for two type-zero circles.

### Three different charges

At $P=54,\lambda=5/2$ the previous bound 7.5 applies at type
zero. On a type-one circle the pivot $z$ and tangent point $e$
satisfy $z+2e=1\bmod24$. The pivot is odd and its unit gap
contains a flex, forcing $3z-1$ within three of a multiple of
24. This leaves only $1,9,17$. No flex is occupied, and at
each of these pivots only one adjacent gap contains a flex.
Uniqueness for an ordered gap gives at most three marks.
With this restriction the box enumeration gives at most 1.5.

The other rows cost at most 0.5. To see this, check the full
box and any omissions still capable of exceeding 0.5. One
extra chain already suffices. Only $(v,j)=(33,21)$ with three
degree-five sites needs a refinement.

* For rank sums 34 and 35 the ordinary coordinate indices
  used include 22 with no two consecutive missing interior
  indices. Thus there is no padding at the end or break between
  segments, since a break would miss two endpoints. Use the
  consecutive lists at a [mark](polyfan_flex.md). The other two
  ranks at its site differ by four. This gives possible pivots
  $4,18,20$ and $3,5,19$ respectively. In the first case the
  two unit neighborhoods at 18 and 20 contain at most one flex,
  since the period exceeds 23 steps or the component is noncompact.
  Using both requires a flex at 19. But $3\cdot19-34=23$ is
  nonzero and smaller than the step order. The second case has
  the same obstruction at 4 since $3\cdot4-35=-23$.
* The split has path length 9 and oval size 15, in either
  parity. All interior path positions occur. A shorter total
  length is excluded by the zero bound through 23. The pivots
  $3,4,5$ give the flex interval $[2,6]$ of length below $15/3$.
  Its one possible flex pays at most two marks.

Both refinements leave at most two marks, as required.

Let $a,b$ count contributing circles of type zero and one.
There are at most 20 contributing rows of all types. With
$q=a+b$ require both
$$
 L(61,24q)\le7\binom q2+\binom a2,\qquad
 7.5a+1.5b+0.5(20-q)\ge570111/13748.
$$
The only possible values of $a$ in this relaxation are 5 through
10. This gives no existence assertion for any of them.
