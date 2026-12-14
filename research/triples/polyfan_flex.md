# Ordinary tangencies near a flex

Work with the hypotheses, charges and notation of
[the price at 12](polyfan_peak.md), for $50\le n\le89$.
An **integral** cubic here is an irreducible cubic over the
algebraic closure. For each integral cubic used below assume at
least one original lies off it, as in the
[label argument](fan-labels.md). The price $p=12$ stays fixed.
The new parameter $\lambda$ counts certain incidences at ordinary
vertices. There are at most six of them per integral cubic, across
all its components of triangular faces, steps and classes.

Write $D(v,j)=6v-12j+66$. Let $K$ be the sum over integral cubics
of the following allowances. For a cubic with retained pieces
$(v_i,j_i)$, use
$$
 \sum_{i:v_i\ge8}\max(0,D(v_i,j_i))+6\lambda .
$$
The last term is unnecessary when no piece has $v_i\ge8$.
Further reductions for small pieces are given below. For
$f=n-4-2[3\mid n]$ the result is
$$
 K\ \ge\ n(n-1)-(2+X+4E)f+12E .
$$

| $\lambda$ | $X$ | $E$ | $A$ |
|---:|---:|---:|---:|
| $1$ | $-11/3$ | $50/3$ | $35$ |
| $6/5$ | $-196/55$ | $365/22$ | $35$ |
| $5/4$ | $-651/188$ | $778/47$ | $35$ |
| $3/2$ | $-113/32$ | $265/16$ | $35$ |

In particular the first demand is $n(n-1)-65f+200$.

## The incidence to count

At an R vertex $A$ take a ray to a G vertex $V$ with mark m11.
Thus the other five neighbors of $V$ are G, and the two neighbors
of $V$ in the word at $A$ are G too. Read the cyclic word at $A$
as
$$
 V_1,V,V_2,B,X,W .
$$
Require the opposite neighbor $X$ to be ordinary and both sectors
beside the ray to $X$ to be triangular. The four other sectors
are triangular by the G rays and $W,B$ are regular. At $X$ the
cyclic order is $W,A,B,Z$. Require at least one of $XBZ,XWZ$
to be triangular, and require $Z$ regular. Such an incidence
will be called a **mark** in this note. Reflect if necessary
to take $XBZ$ triangular.

An ordinary $X$ has at most one claimant $A$, even before
requiring $Z$ regular. Indeed, if there is a failure at $X$,
only the two rays disjoint from it can claim. If all four sectors
are triangles, opposite claimants would put G apices across all
four edges of the surrounding fan. This violates the
[ordinary star test](fan-stars.md#matching-at-rr-and-rx-edges).
For adjacent claimants $A,B$, the apex $V_2$ across $AB$ is G.
In its order starting with $A,B$, the two letters before $A$
are G since the m11 at $A$ makes $V$ and the next neighbor
across $VV_2$ both G. The two after $B$ are G by the m11 at $B$.
This gives the forbidden g55 edge with an ordinary apex and
failure-free ends, by the
[ordinary triangle test](polyfan.md#an-ordinary-apex-opposite-a-g-apex).

The four triangles of the five-letter G run at $V$ are connected
before deleting ears. Hence they have one
[common cubic](polyfan_cubic.md). They include the stars of
$V_1,V,V_2$. The vertex $V$ is live and retained, so we can
assign the mark to a unique piece and its cubic.

### The supports involved

Use lower-case letters for the primal originals dual to supports.
Write $x$ for the support $VAX$ and $e$ for $WXB$. The latter
incidence follows from the ordinary vertex $X$. The supports
at the six regular vertices below are as follows.

| Dual vertex | Three originals |
|---|---|
| $A$ | $x,y,z$ |
| $V$ | $x,b,c$ |
| $V_1$ | $y,b,a$ |
| $V_2$ | $z,c,d$ |
| $W$ | $z,a,e$ |
| $B$ | $y,d,e$ |

Here $y$ is the support $V_1AB$ and $z$ is $V_2AW$. The other
entries follow from the triangles and the opposite rays at $A$.
All the originals in this table are on the common cubic, since
the whole star of a G vertex includes all three supports at each
neighbor. In particular $d$ is the support $BV_2$. At $B$ the
consecutive neighbors $V_2,A,X,Z$ put $Z$ on $d$. Thus $Z$
is the direction through the two originals $x,d$.

**A reducible cubic cannot carry a mark.** Choose any line
component as in the [line classification](polyfan_cubic.md#which-original-points-can-be-on-one-line-component).
Each displayed triple is represented among the twelve originals
of one of the run triangles. Exactly one member lies on the
chosen line. Indeed every triple misses the possibility of two
members on it by regularity and the four originals on the line.
A triple entirely off the line would give three points on the
remaining quadratic, forcing a further line component through
a regular triple, again impossible by the classification.

If $y$ is on the line, then $x,z,d,e$ are off it. The row $W$
puts $a$ on the line, contradicting $V_1$. The case $z$ is
symmetric. Hence $x$ is on the line, $b,c$ are off and $d$ is on.
The direction $Z$ would be high, a contradiction.

### The step on an integral cubic

Use the smooth group law with collinear sum $\kappa$. As in the
[label argument](fan-labels.md), all the displayed points are
smooth. In particular a singular point could not lie on a line
through three distinct points of an integral cubic. Apply the
step description before deletion to $V_1,V,V_2$. Each has an
adjacent G vertex in a run triangle with the same step. Choose
the signed step $h$ by writing $a=x+h$. Substituting all six
triple sums gives
$$
 x+2e=\kappa,\qquad
 y=e+h,\quad z=e-h,\quad b=e-2h,\quad c=e+2h,\quad d=x-h.
$$
For example $x+2e=\kappa$ follows by adding the rows of
$V,W,B$ and subtracting the rows of $V_1,V_2$. Then subtract
row $W$ from row $A$ to get $y=e+h$.

Thus $X$ is the tangent at $e$ through $x$. The chosen $h$ is
indeed a signed step, since $V_1$ is obtained from $V$ by keeping
$b$ and replacing $x,c$ by $a,y$. At $V_1,V_2$ the occupied
shifts of $a,d$ give $x+2h,x-2h$ as well. The
[immediate-neighbor property](fan-labels.md#an-occupied-gap-determines-the-step)
at these three G stars shows that
$$
 x-2h,\ldots,x+2h
 \quad\text{and}\quad
 e-3h,\ldots,e+3h
$$
are consecutive lists of smooth originals in their respective
components, in steps of $h$. For the second list apply the
property at $b,z,y,c$. The two gaps meeting $e$ follow from
$z,y$. On a circle use circumference one and orient the
coordinates so $0<h<1/2$. All six consecutive gaps in the
second list are distinct, since the six terms other than $e$
are distinct originals in the star at $V$ and $e$ differs
from its two neighbors and from $b,c$. In particular no full
turn can have occurred and $6h<1$. On a line choose the
orientation giving $h>0$.

## The flex attached to a mark

Consider projection from $x$ on the original cubic. Its involution
is $J_x(t)=\kappa-x-t$. It fixes $e$, hence preserves each real
component. We use the same
[projection facts](fan-labels.md#an-occupied-gap-determines-the-step)
as for labels. Each preserved circle projects onto an interval
folded at the two fixed points. Each preserved line projects
onto an embedded half-line with endpoint at its fixed point.
The images of distinct preserved components are disjoint.

The direction $X$ is an endpoint of the image of the component
of $e$. The direction $A$ lies at folded distance $h$ from that
endpoint and $V$ lies at distance $2h$. In particular the edge
$XA$ on the support of $x$ goes into this interval. The other
arc to $A$ would have to pass $V$. Therefore the next direction
$Z$ on the opposite side of $X$ is an extreme among the occupied
directions of the component of $x$. Here use all the smooth
originals of that component except $x$ as partners of $x$.

To see this explicitly, when the components coincide, $Z$ lies
in the same interval, so the arc from $X$ to $Z$ outside the
interval must reach the extreme in the opposite order. When
they differ, the arc enters the second interval at an end.
In both cases it contains no occupied direction before $Z$
by the consecutive edges at $X$. Extraneous originals can only
add occupied directions. The partner representing $Z$ is
$d=x-h$.

In the compact case take $t_0$ to be the fold on the side of
this extreme in the component of $x$. Then $x-h$ is nearest
to $t_0$ among the occupied partners in that component, allowing
ties. In the line case a farthest partner is impossible here,
since $x-h$ lies strictly between $x-2h$ and $x+h$ in linear
coordinates. Again $x-h$ must be nearest to the fixed point
$t_0$. In either case the two competitors $x-2h$ and $x+h$
give
$$
 -h/2\le t_0-(x-h)\le h.
$$
On a circle this is the closed interval between the two
midpoints toward those competitors, since $3h<1$. Choose the
lift of $t_0$ in it.

Since $2t_0=\kappa-x$, the point
$$
 f_0=x+\frac{2(t_0-x)}{3}
$$
in local coordinates is a flex in the closed gap $[x-h,x]$.
Indeed $3f_0=3x+2(t_0-x)=\kappa$ in the group. Only the
difference of the lifted coordinates is divided by three.

### At most two marks per flex

For a fixed ordered gap the direction $Z$ is determined by its
two ends. This direction is at just one extreme, since the three
distinct partners $x-2h,x-h,x+h$ give at least two directions.
The exterior side at $Z$ on the support of $x$ is determined.
Consequently $X$ is unique, and so is the claimant at $X$.
This proves the bound of two if the flex lies inside a gap,
allowing one choice of either end as $x$.

Suppose the flex is an occupied endpoint $f_0$. In every event
using it, both adjacent gaps at $f_0$ have length $h$ by the
consecutive lists above. Thus the unsigned step is fixed. There
are three possible pivots $f_0,f_0-h,f_0+h$. All give the
same direction
$$
 Z=\{f_0-h,f_0,f_0+h\}
$$
because $3f_0=\kappa$. For pivot $f_0$ either orientation gives
the same exterior side at $Z$ and hence the same ordinary $X$.

The pivot $f_0$ cannot coexist with either other choice. To
prove this, fix the orientation so that the other pivot is
$x=f_0+h$. Then $d=f_0$ and the regular $B$ has supports
$f_0,e,e+h$. By the triangle $XBZ$, $B$ is an immediate
neighbor of $Z$ on the support of $f_0$. We show that it must
lie on the exterior side there. Project from $f_0$ itself,
using its fold at $f_0$. The direction $Z$ is at distance
$h$ and there is an occupied direction at distance $2h$
from the partner $f_0+2h=x+h$. If $e$ is on another
component, the arc toward that second direction cannot reach
$B$ first. If $e$ is on this component, the two partners
$e,e+h$ for $B$ project together. They are symmetric about
a fold with displacement $h/2$ from it. This fold cannot be
$f_0$, by the empty gaps on both sides of $f_0$. On a line
there is no other fold. On a circle the distance of $B$ from
the fold $f_0$ must be $1/2-h/2>2h$. Again the interior arc
is blocked. Thus $B$ is the exterior neighbor, whereas the
pivot $f_0$ would need an ordinary vertex there.

This proves the bound of two also at an occupied flex. A real
integral cubic has at most three smooth real flexes. In the
group description multiplication by three is injective on
the component group of order at most two and has kernel of
size at most three on the identity component. We conclude
that **at most six marks can be charged to one cubic**.

## The local entry and the cost of an ear

Retain the rows of [the price at 12](polyfan_peak.md) and add
one entry **+flex** of price $\lambda$.

* At $A$ add one for the conditions defining a mark, except
  that $Z$ need not be regular. These conditions are visible.
  The representative word is GGGRXR with no failure, the two
  single flags and an m11 at the middle G. The far bits for
  $AW,AB$ are the failure bits at $X$ beyond $W,B$. At least
  one of them must vanish.
* At any ordinary vertex with exactly three R neighbors and at
  most one failure subtract one. This covers all preceding
  claims with $Z$ nonregular. Indeed $A,B,W$ are R, and the
  uniqueness at $X$ was proved without assuming regularity
  of $Z$. If $Z$ is regular then it too is R by adjacency to $X$.
* At an m11 whose opposite ray does **not** go to an ordinary
  vertex flanked by two triangles, subtract one per single
  flag with the other end inactive. Each such end has tag 4.
  The two failure bits at the opposite ray agree by the
  [sector completion test](polyfan_close.md#equality-of-the-two-opposite-failure-bits).

In the local sum the new entry therefore costs at most
$\lambda$ per mark minus the last subtractions at their price.

Consider an original boundary vertex with G run length $r$
and $t$ incident ears removed. For a component with at least
three original triangles each such ear removes one neighbor,
and the retained degree is $r-t$. As in the
[boundary calculation](polyfan_curve.md#changing-the-boundary-charges),
the net local charge assigned to this vertex and its deductions
is
$$
 C=12+5(r-4)-d_r t
   =12+5(r-t-4)+(5-d_r)t,\qquad
 (d_3,d_4,d_5)=(1/2,3,5).
$$
Thus in addition to the charge for the retained degree, the
surplus $5-d_r$ is available separately at each incident ear.

Suppose a marked $V$ has an incident ear. Choose one such ear.
The other live end of that ear can pay the mark, as follows.

* At a live end with $r=3,4$ use its surplus at this ear, at
  least $2\ge\lambda$.
* At a live end with $r=5$ the ray at the R apex of the
  corresponding flag has mark m11. The
  [paired-ear test](polyfan_80.md#a-restriction-on-ordinary-rays)
  forbids the opposite ray there from going to an ordinary
  vertex flanked by two triangles, since it does so at $A$.
  This gives precisely one of the last subtractions above.

Only one end can ask for this payment by the same paired-ear
test. Each surplus or subtraction is specified by its ear and
end, so it is never used twice. Consequently the only marks
that can cost anything are those at retained vertices of
degree five. Write $s_i$ for the number of these marks in a
piece and $n_{5,i}$ for its number of vertices of retained
degree five. Then for each integral cubic
$$
 0\le s_i\le n_{5,i},\qquad \sum_i s_i\le6 .
$$
In particular no assertion about the number of curves is
needed to use a bound on the individual $n_{5,i}$.

## The piece allowance

Let $v_i,j_i,\chi_i$ denote the retained size, chain count
and Euler characteristic. The curvature identity in
[the original calculation](fan-stars.md#delete-the-one-face-ears)
applied to the retained degrees gives the following bound
on the signed amount left for this piece.
$$
 6v_i-12j_i+66\chi_i+\lambda s_i
 \ \le\ D(v_i,j_i)+\lambda s_i .
$$
Indeed the first two terms of the displayed formula for $C$
in retained degrees sum to $12P_i-30\chi_i$, and
$j_i=P_i+3\chi_i$ for its boundary length $P_i$. The surplus
and the subtractions have paid all other marks. Components
with at most two original triangles have no marks and were
already paid in the boundary calculation.

A piece with no interior vertex needs no allowance, at any
size. To see this, use the individual charges $C$ before
spending the surplus. Every $C$ is at least six. A mark
requires $r=5$, with $C=17-5t\ge7$.

* If a vertex of retained degree at least four occurs, its
  individual charge $C$ is at least twelve. This gives six
  units of excess. Even allowing $3/2$ for a possible mark
  at this vertex, the remaining excess pays for at most five
  other marks, each with shortfall at most $\lambda-1\le1/2$.
  If the vertex is unmarked, six other marks cost at most three
  extra units.
* If all degrees are at most three, the curvature identity
  gives $2n_2+n_3=6\chi_i$. Here $n_d$ denotes the number of
  boundary vertices of degree $d$. If there is more than
  one retained face, the face adjacency graph is a tree since
  $\chi_i=1$ and every vertex is on the boundary. It has at
  least two leaves, each giving a distinct degree-two vertex.
  Thus $v_i\le4$. A single triangle has no possible mark,
  since $r=5$ would leave degree at least three.

The only remaining case has two triangles sharing an edge,
two vertices of degree three and two of degree two. The two
degree-three vertices each have $C\ge7$. They cannot both be
marked. Indeed a marked vertex of degree three had its two end
neighbors of the five-letter G run deleted. Its middle surviving
neighbor is the opposite endpoint of the common edge, in the
direction opposite the claimant $A$. Thus if both are marked
they have the same pivot $x$. Read the triples along this line.
They are
$$
 (x,e-h,e+h),\quad (x,e-2h,e+2h),\quad
 (x,e-3h,e+3h),\quad (x,e-4h,e+4h)
$$
at the first claimant, the two degree-three vertices, and
the other claimant, respectively. This uses the common step
along the two adjacent G stars. Applying the tangent condition
at the other end gives $e-5h=e+5h$, since the two shifts
toward that end must agree in its ordinary direction. Hence
$10h=0$. There is no line case and on the circle $h=1/10$ by
$0<h<1/6$. The union of the two adjacent gaps at $x$ contains
at most one flex since it has length $1/5$ and different flexes
on a circle are separated by $1/3$. Thus both marks use one
flex with the same pivot $x$. The uniqueness argument above
makes them identical, impossible at distinct claimants.
The combined individual excess of two now pays the single
possible mark.

If an interior vertex occurs in a piece of size at most seven,
the six other vertices form its surrounding hexagon. By the
[seven-vertex argument](polyfan_curve.md#changing-the-boundary-charges)
there are no further edges, so $D(7,9)=0$ and every boundary
vertex has retained degree three. The ear payments apply
directly and $s_i=0$. This proves the omission of all pieces
of size at most seven.

### A useful zero-cost test

When $D(v_i,j_i)\le-6$ and $j_i\le18$ there is no positive
amount to pay, even for $\lambda=3/2$.

For $\chi_i\le0$ the difference of at least 66 in the curvature
bound suffices. Otherwise $\chi_i=1$ and $P_i=j_i-3\le15$.
If there is a degree-two vertex it was of type $r=3,t=1$
or $r=4,t=2$, with surplus at least four. In this case use
the curvature bound with that surplus and pay for **all**
marks without using the ear argument. At most $6\lambda\le9$
is needed, whereas the deficit of six and this surplus provide
at least ten. If there is no such vertex, $n_3-n_5=6$ and
$n_4+2n_5=P_i-6\le9$. In particular $n_5\le4$, and after
the ear payments the additional cost is at most $4\lambda\le6$.

More generally a zero value of $D$ can be omitted whenever there
are no retained degree-five vertices. If $D\le-12$ it always
can be omitted. These tests bound the individual terms. The
sum of the extra charges on any one cubic remains at most
$6\lambda$.

## Sizes up to 25

For $a$ smooth originals on a single integral cubic the following
upper bounds apply to its **whole contribution** at the listed
prices. They include the mark allowance. Use the class and neighbor
hypotheses of [the label argument](fan-labels.md), in particular
an original off the cubic. The bounds apply to the $72$ through
$74$ application with the same $p=12$ throughout.

| $a$ | Upper bound |
|---:|---:|
| $12$ through $21$ | $0$ |
| $22$ | $3\lambda$ |
| $23$ | $6+4\lambda$ |
| $24$ | $18+3\lambda$ |
| $25$ | $24+6\lambda$ |

The [connected-piece calculation](fan_labels_boxes.py) bounds
$D(v,j)$ at these sizes and lists the zero cases up to 22. The
[independent calculation](polyfan_flex_boxes.py) obtains the same
bounds by deleting extreme rows. It also computes the allowances
for whole curves above. Here are the details of the latter check.

### Enumerating the coordinate intervals

In each of the [five models](fan-labels.md#integer-labels-away-from-a-pair-of-circles)
a piece has distinct cells in a plane of constant coordinate sum.
Every edge changes the coordinates by a permutation of $(1,0,-1)$.
The three projections of the piece are therefore intervals. Let
$J$ be the sum of their lengths. Each chain uses one coordinate,
so $j\ge J$. The grid bound $12v\le J^2+3$ implies that
$8\le v\le18$ has $D\le-6$. If $j\ge19$ in that range, then
$D\le-12$. Thus the zero-cost test handles all of it.

Use an upper bound $m$ on $a$ for the enumeration. For paths
concatenate into $m$ positions as in the rank model, allowing
all rank sums. For a circle alone iterate actual cyclic triples
in every circle size through $m$ and recover the colors and
coordinate values directly. For a split with path length $l$
use $N=m-l$ as an upper bound on the circle size and both
parities for the difference label. For a repeated path take
length $\lfloor m/2\rfloor$. For separate paths take the sum of
the two lengths at most $\lfloor(m+1)/2\rfloor$ by the
[positive gap between the paths](path-bounds.md#classes-using-a-circle).
Lengths may be increased to this bound for the calculation.

For a complete pair with size $N$ on each component the mixed
pieces have $v\le N(N-5)/2$. To have $D\ge-6$ one must have
$j\le(v+12)/2<4N$ for $8\le N\le12$. Use the
[two-circle lift](fan-labels.md#a-lift-for-two-circles).
Write the cells as $(q,q+d,-2q-d)$ with $3\le d\le N-3$.
Translate to make $\min q=0$. The $q$ width is at most
$\lfloor(j-1)/2\rfloor$ since the other widths sum to at
least one more than this width. The enumeration of this
finite strip shows that no mixed piece can contribute. A
pseudoline-only piece uses the ordinary single-circle model.

For every domain, delete any one of its six extreme rows and
repeat, retaining distinct sets with at least 19 cells. This
reaches every possible intersection of the domain with three
projection intervals of a contributing piece. Indeed, whenever
the current set still has a cell outside the prescribed intervals,
some extreme row is entirely outside them. A piece's actual
intervals therefore occur with their true widths. Ignore sets
whose projections have holes, since a connected piece could not
use these minima and maxima.

If a set has $b$ cells, a piece in it has $v\le b$ and $j\ge J$.
Use all choices with $D\ge-6$, ignoring $D=-6$ when $j\le18$.
When $v=b$ and $j=J$, the graph on the cells is determined.
In each direction there are at most the number of cells minus
the corresponding projection length in unit edges, by counting
along each row. Equality in all three directions is required by
$3v-j$ edges. Thus use every possible unit edge or discard the
case when even that gives too few edges. This gives the degree-five
count. If $v<b$ or $j>J$ allow six marks.

For $m\le21$ the only zero case has $v=19,j=15$ with projection
lengths $(5,5,5)$ and no degree-five vertex. No case with
$D=-6$ and $j\ge19$ occurs. For $m=22$ the only additional
zero cases are these.

| $v$ | $j$ | Projection lengths | Degree-five vertices |
|---:|---:|:---|---:|
| 21 | 16 | 5, 5, 6 | 0 |
| 23 | 17 | 5, 6, 6 | 1 |
| 25 | 18 | 6, 6, 6 | 2 |
| 27 | 19 | 6, 6, 7 | 3 |

The last row occurs only in the single-circle model. The
others occur for ranks, one circle and split. These are
necessary possibilities from the interval test, without
an assertion of geometric realizability.

### From one piece to one curve

Only sizes 22 through 25 need this step. The largest single
domains have 35, 40, 46 and 51 cells respectively. Let $b_0$
be the smallest piece size left after dropping cases with
nonpositive allowance. Three contributing pieces cannot be in
one class, since $3b_0$ exceeds that domain bound. Across
different classes use the
[neighbor expansion](fan-labels.md#charging-one-layer-of-neighbours):
a nonempty class of $v$ cells uses at least
$
 T(v)=v+\left\lceil\sqrt{12v-3}\right\rceil+3
$
distinct exact triples on that cubic. This also applies to a
selected subset of a class. Check that $T(2b_0)+T(b_0)$ and
$3T(b_0)$ both exceed $\lfloor m(m-1)/6\rfloor$, the elementary
pair bound on internal triples. This excludes every way to
choose three contributing pieces.

For two possibilities $(v,J,D,s),(w,K,D',s')$ from the scan,
with $s,s'$ the respective upper bounds on mark counts, require
either that $v+w$ fits the single-domain bound or
$ v+w+J+K+6\le\lfloor m(m-1)/6\rfloor . $
The second comparison is the expansion for different classes.
The allowance for the two pieces together is at most
$D+D'+\lambda\min(6,s+s')$. Maximizing over zero, one and two
pieces gives the table, using twentieths throughout.

## Arithmetic checks and summation

For a reducible piece the preceding exclusion of marks leaves
the [usual high-line payment](polyfan_peak.md#numeric-checks)
unchanged except for the prices. For $4\le r\le13$ and
$V_r=\lfloor r(89-r)/2\rfloor$ the table verifies for each
$8\le v\le V_r$ the inequality
$$
 V_r\max(0,6v-12j_0(v,r)+66)
 \ \le\ v\left((X+4E)\binom r2+4E(r-3)-2r A\right).
$$
The smallest slack divided by $v$ is $2075/16$, at
$\lambda=3/2,r=5,v=9$. The earlier Euler payment is used
unchanged. The new entry is accounted for separately by the
piece allowances just proved. Thus the
[original summation](fan-stars.md#from-local-charges-to-an-integral-curve-demand)
gives the claimed inequality with $2+X+4E>0$.

The [table](polyfan_flex.csv) is indexed by $\lambda$.
Run the price checks and both small-piece calculations from
the repository root.

```text
python -B triples/polyfan_flex.py
python -B triples/polyfan_flex_audit.py
python -B triples/fan_labels_boxes.py
python -B triples/polyfan_flex_boxes.py
```

The [first check](polyfan_flex.py) extends the earlier generator
and checks 27,380 local inequalities. The
[independent audit](polyfan_flex_audit.py) uses the full
orientation enumerator from the preceding independent audit,
adding the test at each possible m11 ray and counting the R
neighbors by their e entries at X. It checks 265,620 local
inequalities. Both independently check 13,240 high-line
inequalities. The independent interval scan visits 375,005
sets across the six size bounds from 20 through 25.
Verification uses integer arithmetic. The
optional proposal uses SciPy. The cubic incidences, projection
arguments and correspondence of charges to the pieces are
mathematical inputs to these arithmetic checks.
