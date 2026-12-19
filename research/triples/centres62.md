# A common triple at the centres of two circles

Assume the [frontier hypotheses](frontier60.md). This comparison
excludes $m=27,28$ at 61 and $28\le m\le33$ at 62, where $m$ is
the largest smooth population on an integral cubic. The
[high-line calculation](euler65.md) has already excluded four
collinear originals for all these cases.

## Prices

Use the [separate ear charges](rays65.md) with $P=54$ and
$\lambda=3$. The [integer column](centres62.csv) has denominator
35840, $X=-6173/1792$ and $E=7341/448$. The ear obligations depend
on the separate prices $\alpha,\beta,\rho$. The increase in
$\lambda$ affects only the retained marks. The polygon argument at
six and seven vertices allows two such marks, and at eight or more
vertices the unmarked amount on a polygon is at most $-18$.
The [grid check through 29](compact60.md#a-positive-piece-needs-at-least-30-sites)
already allows three per mark. Thus a positive piece has at least
30 sites. Its allowance in **half units** is
$$
 W(v,j,s)=12v-27(j-9)-84+6s,\qquad s\le\min(6,n_5),
$$
where $n_5$ counts sites of retained degree five. At most six
marks are due on the entire curve.

Use one row per contributing curve. The table gives prices in
ordinary units. Ordinarily the row consists of all smooth originals
on the curve. A row charged above the light price must be a closed
circle in unit step coordinates and is called heavy. There is one
change of row size described below the table.

| Size | Light | Heavy | Class size | Two distinct classes |
|---:|---:|---:|---:|---:|
| 24 | 3 | 9 | 46 | |
| 25 | 12 | 15 | 51 | |
| 26 | 19.5 | 24 | 57 | |
| 27 | 30 | 45 | 64 | 55 |
| 28 | 42 | 48 | 70 | 60 |
| 29 | 57 | 66 | 77 | 66 |
| 30 | 70.5 | 81 | 85 | 73 |
| 31 | 87 | 102 | 92 | 80 |
| 32 | 103.5 | 120 | 100 | 87 |
| 33 | 126 | | 100 | 94 |

Sizes below 24 have price zero. A closed 33-circle at 62 is
impossible. Of the $33\cdot29$ cross pairs, at most $29\cdot28$
are covered by triples with two exterior points and at most
$2\cdot33$ by tangents. At most 58 pairs are ordinary.
If a single positive piece uses a shorter circle, use the heavy
price for that shorter size. It fits the light price for the entire
curve with one exception. For a 27-circle on a support of 28 with
charge above 42, use the **27-circle itself** as a heavy row of
size 27. The spare point can be ignored, since only the listed
points enter the intersection tests.

### A single positive piece

Use the [five label domains](fan-labels.md). On a circle of order
$h$ normalize the collinear sum $t$ by translation and sign to
zero, or to zero or one when $3\mid h$. Count all pivot and
tangent ranks $z,e$ satisfying
$$
 z+2e=t,\qquad 3z-t\in[-3,3],\qquad z-e\notin\{-1,0,1\}
 \quad\bmod h.
$$
These are necessary by the [flex argument](polyfan_flex.md).
The counts bound the marks by $3,4,3,6,3,4,3,4,3$ respectively
at sizes 24 through 32.

Use the three smallest projection intervals of a connected piece.
Each intermediate integer occurs. Their lengths sum to $J\le j$.
A singleton projection forces $j\ge 2v+1$ and gives no positive
charge. In each intersection with a domain take all subsets of
size $v\ge30$ while $W(v,J,s_{\max})$ can exceed the proposed
bound. Discard those missing a projection level. Draw every unit
edge and set $j_0=3v-E_0$. With $s$ bounded by the degree-five
count and the mark limit, $W(v,j_0,s)$ is an upper bound. Each
missing edge costs 27 half units and can create at most two more
degree-five sites.

There is an extra conclusion at sizes 24 and 27 with $t=0$.
For **every** subset above the light price the site $(0,0,0)$
is present. This is the triple
$$
 \{0,h/3,2h/3\}
$$
by the circle gap coordinates. Thus the central triple is a
retained G vertex of that heavy row.

For complete mixed pairs of equal circle size $N$, the separate
circle contributes zero. The mixed size is at most $V=N(N-5)/2$.
Only $11\le N\le16$ need consideration. A positive charge
requires $j\le9+\lfloor(12V-84+36)/27\rfloor<4N$. In the
[lifted strip](fan-labels.md#a-lift-for-two-circles) take the least
$q$ to be zero and allow $3\le d\le N-3$ in $(q,q+d,-2q-d)$.
The other two widths total at least the first width plus one.
Even allowing all six marks, the box sizes truncated at $V$
give at most the light price for a single piece. For two pieces
the size sum is at most $V$, which also fits the class size tests
below.

### Several positive pieces

Use $j_v=\lceil\sqrt{12v-3}\rceil$. Through size 26 one class
has fewer than 60 sites and two classes need at least
$2(30+19+3)=104$ nominal triples by expansion, above the ceiling
100. At larger sizes use the [two-class test](fan-labels-dense.md)
and the domain sizes in the table. The mixed capacities at 28, 30
and 32 are 63, 75 and 88, respectively.

* At 27 through 32 three distinct positive classes require
  $3\cdot52=156$ nominal triples, above the ceiling 155. For two
  pieces use their class size or the two-class cutoff, as
  applicable, and sum $W(v,j_v,0)$ with six marks in total.
  Outside the full circle the respective single-class sizes
  are at most $57,64,70,77,85,92$. For the full circle use
  its mark limit. These comparisons give the stated prices.
  In particular two pieces at 27 cannot exceed 30. Three
  pieces fit only in one class and cost less than the light
  price. Four pieces cannot fit.
* At 33 all noncircle classes have size at most 94. For one
  or two classes use at most 100 sites altogether. A pair of
  pieces of total size above 94 must use a 32-circle and has at
  most three marks. With three or more classes the nominal
  ceiling 166 leaves at most $166-3\cdot22=100$ sites by
  expansion. Enumerating sizes from 30 with total at most 100
  gives the bound 126 for all several-piece cases.

## How a shared nine-set identifies the centre

Consider two heavy rows, neither of size 30. Nine shared points
would form a complete intersection by Bézout. On either circle
the [divisor sum](nine.md#the-sum-at-a-complete-intersection)
is $3t\bmod h$. For the nine-set let $T$ count internal triples,
and $B_i$ tangent pairs on side $i$. Each pair outside the
internal triples must be tangent on at least one side. Otherwise
its two different completions give a four-point line. Thus
$$
  3T+B_1+B_2\ge36,\qquad 3T+B_i\ge27
$$
since $B_i\le9$. Prescribe the eight smallest ranks and recover
the last from the sum. Among all sets passing the second test,
the following are the only values of $T$ and the largest $B_i$.

| $T$ | 7 | 8 | 9 | 10 |
|---:|---:|---:|---:|---:|
| Maximum $B_i$ | 7 | 4 | 3 | 6 |

Only ten triples can pass both tests. Every such nine-set has
$h=24$ or 27 and $t=0$. The three points incident to four of
the ten triples are precisely $0,h/3,2h/3$. This identifies the
central triple intrinsically, so the two heavy rows would have
the same retained G vertex. A retained site belongs to only one
component and charged cubic. The two heavy rows therefore share
at most eight points. For the possible smaller row on a 28-point
support the same divisor argument applies to its nine actual
common points.

## Very large circles and packing

Two heavy rows of sizes $a,b\ge30$ cannot coexist at 62.
With $k\le9$ common points write $x=a-k$, $y=b-k$ and
$z=62-a-b+k$. Of the $xy$ pairs between the exclusive parts,
at most $z\min(x,y)$ can be completed by points outside the
union. A completion inside either row requires a tangent pair on
that circle, by closure. Each tangent pair can cover at most
two of the $xy$ pairs. Even allowing 58 ordinary pairs this gives
$$
 xy\le z\min(x,y)+2(a+b)+58,
$$
which fails for every $30\le a,b\le32$ and $0\le k\le9$ with
$z\ge0$.

Order rows by decreasing size with heavy rows first in ties.
There are at most $\lfloor n(n-1)/180\rfloor$ rows by the
disjointness of retained sites. For every prefix of length $q$,
total membership $H$ and $b$ heavy rows of sizes other than 30,
use the balanced point loads
$$
 \sum_{i=0}^{H-1}\lfloor i/n\rfloor+\binom b2\le9\binom q2.
$$
The comparison with $n(n-1)-f(2+X+4E)+12E$ gives the exclusions.

| $n$ | Largest row allowed | Upper sum | Demand | Gap |
|---:|---:|---:|---:|---:|
| 61 | 28 | 198 | $363669/1792$ | $8853/1792$ |
| 62 | 33 | $519/2$ | $233713/896$ | $1201/896$ |

[The direct check](centres62.py) uses interval masks and the
last-rank constraint. [The second check](audit_centres62.py)
replays the oriented local inequalities, uses gap coordinates
and extreme-row peeling, joins complementary four- and five-sets
and packs in descending price order. Both are included in
[the frontier replay](verify_frontier60.py). The finite checks
assume the geometric inputs stated above.
