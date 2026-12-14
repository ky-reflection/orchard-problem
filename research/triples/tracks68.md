# A conditional upper bound of 738 at 68

Under the [frontier hypotheses](frontier60.md), a violation at 68
requires **exactly 738 three-point lines, 64 ordinary lines and no
line with four or more originals**. The desired bound is 737.
The largest smooth population $m$ on an integral cubic must be
47 through 53 by the other frontier tests. A distinct integral
cubic must carry at least **22** smooth originals, at least **23**
when $m\ge52$. In the dual arrangement the only possible
nontriangular faces are 61 quadrilaterals, or 59 quadrilaterals
and a pentagon. For $m\ge51$ only the first option survives.

The [strengthened corner test](corner68.md) uses this intermediate
bound to rule out equality for all seven populations.

## Prices and the equality case

Put $e=\binom{68}2-3t_3$. Under a violation $e\le64$, and every
original has odd defect degree since 67 partners are available and
an exact triple pairs two of them. Use the [rim prices](polyfan_rim.md)
at $P=48,\lambda=3/2$. The unmarked amount of a piece is
$6v-12j+66$. The following bounds are in ordinary units. The pair
column is a cutoff for separate comparisons. The primary column
bounds the whole unmarked primary, and the secondary column includes
marks on all other cubics. Add nine once for the primary marks.

| $m$ | One class | Pair cutoff | One piece | Primary | Secondaries | Total | Initial $Z$ cap |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 47 | 200 | 193 | 582 | 582 | 117 | 708 | 2 |
| 48 | 210 | 199 | 624 | 624 | 93 | 726 | 2 |
| 49 | 210 | 203 | 624 | 624 | 75 | 708 | 2 |
| 50 | 210 | 212 | 624 | 624 | 63 | 696 | 2 |
| 51 | 210 | 212 | 630 | 630 | 45 | 684 | 1 |
| 52 | 210 | 211 | 630 | 630 | 33 | 672 | 1 |
| 53 | 216 | 203 | 630 | 636 | 22.5 | 667.5 | 1 |

With $(X,E,A)=(-137/48,261/16,35)$ the demand is at least
$$
 68\cdot67-64(2+X+4E)+12E=7565/12.
$$
A high line would raise demand net of its own charges by more
than 124. Indeed for each possible multiplicity $4\le r\le13$
use the [high-line calculation](polyfan_peak.md) with
$V=r(89-r)/2$ and $j_0(v)=\min_{2\le w\le r-2}(w+\lceil2v/w\rceil)$.
The check is
$$
 (X+4E)\binom r2+4E(r-3)-2rA-
 V\max_{8\le v\le V}\frac{[6v-12j_0(v)+66]_+}{v}>124.
$$
Also $e$ is 1 modulo 3. Lowering it by three raises demand by
$3(2+X+4E)$. Either increase would exceed every total in the
table. Thus $e=t_2=64$ and $t_3=738$.

Let $F_d$ count dual faces of length $d$ and put
$Z=\sum_{d\ge5}(d-4)F_d$. The [Euler allowance](polyfan_peak.md#euler-allowance)
credits $3E(d-4)$ on each long face before unmatched claims.
Encode ordinary corners by X and the other corners on the face
by R. In units of $1/384$, an R with two X neighbours costs at
most 520, an R with one X costs at most 2136 and an X between
two R costs at most 736. Other corners cost zero. Enumerating
binary cycles at lengths five and six gives at most $E(d-4)$.
For $d\ge7$ use $7\cdot2136/384\le3E$. Hence demand increases by
at least $2EZ$, giving the last column. Since
$\sum_{d\ge4}(d-3)F_d=61$, the possibilities for $(F_4,F_5,F_6)$
are $(61,0,0),(59,1,0),(57,2,0),(58,0,1)$, only the first two
when $m\ge51$. There are no larger faces.

## The secondary and the long faces

Use [the price of five halves](chords66.md#a-price-of-five-halves-per-mark).
Demand becomes $11199/17$, while each unmarked primary cap plus
15 is at most 651. Supports through size 20 cost zero. For size
23 or larger the marked price at $3/2$ plus six suffices. Indeed
the retained marks cost one extra unit each, at most six on the
whole cubic. The changes at ears are already covered by the local
rows. This comparison also applies to pieces previously contributing
zero, by taking positive parts after increasing the mark price.

### Small supports at the higher price

For sizes 21 and 22 the marked caps are $3/2$ and $15/2$.
Use the [small domains](polyfan_flex_boxes.py). A positive piece
requires $v\ge21$ by the five-halves calculation and $D\ge-12$
since at most 15 can be added. Hence $j\le(v+13)/2$. For the
full pair with circle size $N$ use $v\le N(N-5)/2$ to extend
the lift through this larger cutoff, still below $4N$ in
chain count. The first width is at most $(j-1)/2$.

Intersect each model with three coordinate intervals. With sum
of widths $J$, enumerate all subsets of size at least
$\max(21,2J-13)$ within the population cap. This includes the
bounding box of each candidate since $J\le j$. For a subset
with $l$ unit edges and $s$ vertices of degree five in its induced
grid graph, use
$$
 12l-30v+66+(5/2)\min(6,s).
$$
Omitting an edge raises $j=3v-l$ by one and can create at most
two more degree-five sites, so this remains an upper bound.
Every positive subset has $v\ge23$. Two cannot occur on the
same support. Within one class the capacity is below 46, and in
distinct classes twice the [expanded size](fan-labels.md) at 23
exceeds $\lfloor22\cdot21/6\rfloor$.

At 21 positivity requires a full 21-circle with sum nonzero
modulo three. Translation and reversal reduce its sum to one.
Two such circles share at most eight points. On a common nine
the [completion test](marks66.md#incompatible-completions) requires
$3T+B_1+B_2\ge36$ for internal triples $T$ and tangent pairs
$B_i$, since high lines have already been excluded. The maximum
of $3T+2B$ over all nine-subsets of this circle is 33.

### Packing and Euler surplus

For each decreasing prefix of $q$ contributing secondaries of
total size $H$ with $b$ of size 21, impose
$$
 L(m,9q)+L(68-m,H-9q)+\binom b2\le9\binom q2,\qquad
 L(s,z)=\sum_{i=0}^{z-1}\lfloor i/s\rfloor .
$$
The balanced sum is minimized at inside load $9q$ since
$9(68-m)\le12m$. Stop a branch on failure. Here are the maxima
in ordinary units. The restricted column imposes that all
secondaries have size below $a_0$. The total uses the unrestricted
column and includes primary marks.

| $m$ | $a_0$ | Restricted | Unrestricted | Total | Final $Z$ cap |
|---:|---:|---:|---:|---:|---:|
| 47 | 22 | 31.5 | 141 | 738 | 1 |
| 48 | 22 | 19.5 | 99 | 738 | 1 |
| 49 | 22 | 13.5 | 81 | 720 | 1 |
| 50 | 22 | 9 | 69 | 708 | 1 |
| 51 | 22 | 7.5 | 51 | 696 | 0 |
| 52 | 23 | 12 | 39 | 684 | 0 |
| 53 | 23 | 7.5 | 28.5 | 679.5 | 0 |

The restricted column plus the primary cap and 15 never exceeds
$658.5<11199/17$. Thus the largest secondary size $a$ is at least
$a_0$. Also $a\le77-m$ by the nine-point intersection bound and
at least $m+a-68$ originals are shared. In particular at $m=53$
the secondary has 23 or 24 smooth originals and at least eight
shared points.

At this price $E=4356/272$ and the three unmatched prices above
are $(276,693,576)/272$. Enumerating the same cycles gives net
increases of at least $10254/272$ for a pentagon and $22212/272$
for a hexagon. A hexagon is too expensive in every row, and even
one pentagon needs more than 696. Two pentagons remain to test at
47 and 48 only.

* At 47 every prefix reaching $11199/17+2\cdot10254/272$ at the
  new price falls below $7565/12+4\cdot261/16$ at the old price,
  including primary marks in both comparisons.
* At 48 the only such prefix is a single secondary of size 29.
  Use the [exclusive pair bound](polyfan_rim.md#a-cut-on-the-exclusive-points)
  with ordinary piece cap 582 and pair cutoff 199 on the primary,
  testing full path, split and circle exceptions separately.
  The joint unmarked bound is 696. Even adding 30 for marks fails.

### Consequences for the remaining arrangements

The ordinary graph has degree sum 128, so at most 30 vertices
have degree at least three and **at least 38 have degree one**.
Each of the latter lies on exactly 33 triples. In the dual each
corresponding line has 34 vertices. The whole arrangement has
802 vertices, 2342 edges and 1541 faces. Thus the only remaining
$(F_3,F_4,F_5)$ are $(1480,61,0)$ and $(1481,59,1)$.

Color the faces by the sign of the product of the 68 defining
linear forms. Even degree makes the sign well defined in the
projective plane. Each color accounts for 2342 edge incidences.
In the first case the quadrilateral count of each color is 2
modulo 3. In the second case the color of the pentagon has a
multiple of three quadrilaterals, and the other color has 2
modulo 3. These are additional necessary conditions only.

## Selecting 49 points

Write $k=68-m$. Select 49 smooth originals on the primary, let $T$
count their internal triples including those on longer lines,
and put $D=\binom{49}2-3T$. Let $B$ count exact triples using two
selected points and one outsider. At least $D-B$ defects are internal.
The 19 outsiders require at least ten defects incident to them by
parity. At least $19\cdot31-2B$ cross pairs are defective, since
each outsider has only 18 other outsiders to pair with selected points.
Thus
$$
 L(T)=\max\left(D-54,\left\lceil(D+19\cdot31-64)/3\right\rceil\right)
 \le B\le19\cdot24.
$$
In particular $T=0$ is impossible. We use this test before applying
the prices, so none of the tests below assumes the equality case.

### Long segments

Take the first 49 ranks of any [segment](segment.md) of length
at least 49. Its collinear sum is literal or fixed modulo the step
order $q\ge49$. Count distinct triples using all allowed sums
in $[0,144]$. A smooth spare completing a selected pair $i,j$ has
residue $t-i-j$ modulo $q$, outside the selected ranks. Distinct
such spares use different residues. Sum the largest available
pair multiplicities for the number of spares allowed.

For multiple formal sums enumerate $49\le q\le144$ and
$0\le t\le\min(q-1,144-q)$. For the actual number $49\le u\le m$
of smooth originals on this closed grid require
$$
 (68-u)(2u-67)-64\le2k\lfloor(q+45)/8\rfloor
$$
by the [grid bound](pencil-grid.md#a-finite-closed-grid). Only
$u-49$ smooth spares can help. At each exterior point $X$ keep
the [marked tangent count](deep_cut_72.md#a-spectral-estimate-using-the-marked-tangents)
$D_X$ on the selected pairs. At threshold four with $r\le3$
occupied intervals the number $T_X$ of marks satisfies
$$
 8T_X\le q+5r+2\sum_{j=2,3}3(j-1)(4-j)+D_X\le q+39+D_X.
$$
The sum of $D_X$ is at most the number of selected ranks $i$
with $t-2i$ another selected rank modulo $q$. Take the smaller
of this aggregate bound and $k\lfloor(q+45)/8\rfloor$.

For a single formal sum reflect to $t\le72$. The test $L(T)\le456$
forces $t>48$. Put $c=t-48$, $d=96-t$. Use at most $m-49$ smooth
spares, maximizing over orders from $145-t$ through 97. Larger
orders give the same multiplicities as literal sums. Count actual
tangent candidates $0\le t-2i\le48$, $t\ne3i$ separately.

Apply the [shared levels](middle60.md#sharing-the-available-chords-of-a-segment)
and [single-interval bounds](even70.md#long-segments). Let $h$ be
the integer part of the excess of the real period over 48, clipped
at $d$, using $d$ also in the noncompact case. For $a=c,d$ take
$0\le i<j$, $i+j<a$. Sort $2i,2j,2(a-h-i-j)-1$ and negate the
middle coordinate. Peel strict coordinate minima in successive
levels. For $r$ pencils using separate compact intervals the bound
on all exterior nontangent marks is
$$
 \min(14r,\sum_b\min(r,b))
 +(k-r)\max(\lfloor(2d+1)/5\rfloor,\min(13,2h)),
$$
where $b$ runs over both lists of level sizes. Maximize over $h,r$.
For $m=49,\ldots,53$ the minimum gaps below $L(T)$ in the two
tests are respectively $(4,4,22,113,259)$ and $(8,7,5,3,2)$.

### A full oval and one path

For a [split](deep_cut_split_slope.md) of size at least 49 keep
the whole oval of size $N$ and shorten the pseudoline path to
$x=49-N$. The case $N\ge49$ gives 49 points with no internal
triple, and otherwise $25\le N\le48$. Put
$$
 \tau=\min_{\sigma=0,1}\#\{0\le i<N:(2i+\sigma)\bmod N<x\}.
$$
These are lower bounds for the mixed tangent records. There are
at most $\lfloor(Nx-\tau)/2\rfloor$ internal oval-oval-path triples.
Only a closed grid can add path triples, at most
$\lfloor\binom x2/3\rfloor$. For $N\ge36$ first use $\tau\ge x-1$.
When the resulting $L(T)$ does not already exceed 456, compare
it in the closed case to
$k\lfloor(2N+45)/8\rfloor+24(m-49)$. In the nonclosed case omit
the path triples and use $k\max(p+q)+(m-49)\lfloor N/2\rfloor$,
with the [slope constraints](deep_cut_split_slope.md) on $p,q,d$.

For $25\le N\le35$ the [restoration test](path-bounds.md#finite-cosets-and-long-paths)
at order $2N$ excludes closure for every possible actual occupancy.
Use the [weighted defect count](even70.md#fifty-selected-points-on-a-split).
An outsider supplying $b$ chords costs at least $\max(31-2b,1/2)$
in cross defects plus half its defect degree among outsiders.
Adding $D-\sum b$ internal defects gives
$$
 2(D+19\cdot31-64)\le\sum W(b),\qquad
 W(b)=6b-\max(0,4b-61).
$$
At each exterior point use $b=p+q$ from the slope constraints.
A smooth spare supplies at most $\lfloor N/2\rfloor$ chords.
The two completion cosets for same-component pairs are distinct,
and mixed pairs complete on the occupied oval.

* At $N=27,28$ the path needs at least $x(x-1)+\tau-60-x$
  incidences from supplied chords. Indeed the path pairs without
  internal completion give $x(x-1)$ incidences and the mixed
  tangencies give at least $\tau$. The other $68-x$ originals
  require at least that many units of the total degree budget 128.
  Add eight times the required incidence count to the left and
  eight times $2p+d$ to each exterior allowance. A smooth spare
  using path pairs gives at most $\lfloor x/2\rfloor$ such pairs,
  otherwise it gives no path incidences.
* At $N=30$ the only choice giving 16 is $(p,q,d)=(8,8,1)$.
  With holes indexed 0 through 10 the [endpoint test](middle60.md#the-oval-and-the-two-ends-of-a-list)
  puts the unique mixed tangent at a path rank
  $z\in\{-3,-2,-1,11,12,13\}$. For any fixed sum $\sigma$ at most
  eight records $(i,z)$ solve $2i+z=\sigma\bmod30$. Each is
  available only once, so all but at most eight exterior points
  supply at most 15 chords.

The smallest weighted gap is 12 for every $m$ tested.

## Two paths and the primary price

Use the [dense class tests](fan-labels-dense.md) and the
[price comparisons](middle60.md) with the preceding exclusions.
AAA paths have length at most 48 and a split with one path has
total size at most 48. For three different paths of lengths
$x\le y\le z$, two share a real component. Their disjoint spans
total at least $x+y-2$ steps, strictly below the real period
in step units. Distinct literal sums in the same class are thus
spaced by at least $\max(z,x+y-1)$ for the comparison of two ABC
sums. At an exceptional pair above the cutoff use
[the class profile](pair_profile.py) for the two largest profitable
classes, allowing both orders also for a separate pair with a
common circle. Use the ordinary partition bound for the remaining
pairs and the [balanced packing calculation](middle60.py) for the
marked secondaries.

For AAB pad through $\min(m,51)$ and test every larger support
$u=x+y$ separately. Here $x$ is the length of the repeated path A.
There are 33 exceptional sums above the piece price 630 at $m=52$
and 103 at $m=53$, all with $x\ge y$. For each AAB sum $t$ the
[determinant and defect tests](fan-labels-dense.md#a-necessary-relation)
exclude any additional AAA or ABB triple. If a BBB sum $j$ is
present, twice the difference of the path origins equals $t-j$
steps. At finite step order $h$ the closed coset has order at
most $2h$, and the grid lower bound is at least 91. Thus $h\ge46$.
Count all AAB and BBB triples congruent to the two sums. With
$b_z$ the resulting number of internal partners at $z$, the
[degree test](even70.md#two-paths)
$$
 68-u+\sum_z\max(1,2u-69-b_z)\le128
$$
fails. Orders through $3x$ suffice since the last represents all
larger orders and infinite order.

For AAB alone start at $h=x$, except that $u=m$ would then close
the A path to a circle. Only $h=x,x+1$ with $h<u-1$ survive the
degree test. The two paths cannot fit on the same component by
the span bound, so A is on the oval by the component rule for
collinearity. The pseudoline grid is nonclosed because distinct
BBB rank sums cover every residue. The oval grid lacks at most
one point. For each exterior point use
$$
 p\le\lfloor y/2\rfloor,\quad 2q\le h+2,\qquad
 3p+q\le h+6,\quad 3p+8q\le2h+29\quad(p>0)
$$
where the last two inequalities require $p>0$. Indeed the
[slope argument](deep_cut_split_slope.md) counts all grid roots
of the marked directions. A mixed chord completing at the missing
oval point is a direction with two distinct oval roots, counted
in $q$ just like an oval pair. Only actual oval tangencies repeat
a root, at most twice in all. With $T$ the congruent AAB count,
each surviving case fails
$$
 \binom u2-3T-64+\lceil(68-u)/2\rceil
 \le k\max(p+q)+(m-u)\lfloor u/2\rfloor .
$$

## Reproduction

Run `python -B tracks68.py` and `python -B audit_tracks68.py` here.
The second script recounts selected pairs directly, reconstructs
the tangent endpoints and enumerates path degrees from triples.
It also uses bit masks for the small supports and tests secondary
packing by dynamic programming over all possible inside loads.
It shares the piece test and does not independently establish
the geometric lemmas. Both checks run in `python -B verify_frontier60.py`
along with the earlier price and frontier checks.
