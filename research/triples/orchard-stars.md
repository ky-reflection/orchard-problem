# Closed stars on one cubic

We bound the contribution of all retained pieces on one integral real
cubic. There are two uses of the bound. At integer prices we keep one
item per class, with its own cost in exact triples. At real prices we
can combine the whole cubic into one quadratic bound.

## Statement and geometric inputs

Suppose a set of $n\ge75$ real points violates the orchard bound, so
at most $f=n-4-2[3\mid n]$ unordered pairs are defective. Let $m$ be
the maximum number of smooth originals on an integral cubic. Work in
the range $k=n-m\ge9$. Fix a cubic with set $S$ of $a\ge12$ smooth
originals. Write $t(S)$ for the number of lines containing exactly
three originals, all in $S$. A singular original is outside $S$.
Since $n-a\ge k\ge9$ and at most one original is singular on this
cubic, there is an original off it.

Among the [pieces after one round of ear deletion](fan-stars.md#delete-the-one-face-ears)
with the [star and chain hypotheses](fan-labels.md) on this cubic,
consider only those with $v\ge8$ centres. Write $j$ for the number
of chains in a piece, including singleton chains.
For $p\ge12$ put

$$
 B_p(v,j)=6v-p(j-9)-42 .
$$

Keep just the pieces with $B_p>0$. Their centres are distinct across
all pieces. Classes are those of [the segment construction](fan-labels.md#actual-segments-and-classes).
We recall the properties used below.

**Real prices.** If any piece remains then $a\ge23$ and $a-9>p$.
Writing $x_0=a-9$, we have

$$
 \sum_{\text{pieces}} [B_p(v,j)]_+
 \le [C_p(a)]_+,\qquad
 C_p(a)=x_0^2+(3-2p)x_0+p^2/2+6p-36 .                     \tag{1}
$$

**Integer prices.** Use the following two functions of the width $J$.
For $\alpha\in\{1,2\}$ and $s\ge6$ put

$$
 F_{\alpha,s}(J)=J^2+3-(\alpha+1)(J-s)_+^2-6(J-s)_+,
 \qquad M=s+(s-3)/\alpha .
$$

The maximum is at $M$. On $J\ge s$ the function equals
$F_{\alpha,s}(M)-\alpha(M-J)^2$. Set

$$
 h=\min(a,\lfloor(n+3)/2\rfloor),\qquad
 F_2(a,J)=F_{2,a-6}(J),\qquad F_3(h,J)=F_{1,h-6}(J).
$$

The subscripts on $F_2,F_3$ count the corners used in the proof.
For either function $F$ let $R_F(v)$ be the least integer $J\ge9$
with $F(J)\ge12v$, or infinity if none exists. Write $R(v)$ for
the smaller of the two values. For each nonempty class $c$ with
$V_c$ retained centres there is an integer $24\le v_c\le V_c$ such
that

$$
 \sum_c \big(v_c+R(v_c)+3\big)\le t(S),\qquad
 \sum_{i\in c} B_p(v_i,j_i)\le [B_p(v_c,R(v_c))]_+ .     \tag{2}
$$

Here $i$ ranges over the retained pieces of that class. Thus bounds
on the size of one class or the sum of two class sizes apply to the
items as well. The item need not be an actual piece.

## Centres and their neighbours

A centre represents an exact triple. Its six neighbours are also
exact triples on $S$. In the smooth group law they keep one entry
fixed and move the other two by opposite steps. By the
[actual gap rule](fan-labels.md#an-occupied-gap-determines-the-step),
the step stays in the identity component and the two shifts of each
central entry are its immediate neighbours on that real component.
Here the closed star consists of the centre and its six neighbours.

At a fixed positive step join consecutive originals of $S$ at just
that gap. Each resulting segment is a path or a full circle. A class
fixes the step, the multiset of three segments and the sum label
specified below. Closed stars from different classes are disjoint.
Indeed on a shared triple the first star leaves some central entry
unmoved. Both actual gaps there have its step, and the second star
uses at least one of them. This recovers the step, hence the segments
and the sum label. Every piece belongs to one class.

Index a path by consecutive integers from zero and a full circle of
length $N$ modulo $N$. Repeated entries in the same segment are at
least three steps apart at a centre, in both directions on a circle.
This follows from the nine distinct entries of the star. Thus one
move preserves strict order. Each participating segment has at least
four entries, and one used twice has at least eight, by the
[four consecutive columns](fan-labels.md#actual-segments-and-classes).

For the [five planar models](fan-labels.md#integer-labels-away-from-a-pair-of-circles)
use the following equivalent choice of integer coordinates.

* With no full circle, concatenate the distinct paths once each in
  fixed order. Keep the three increasing ranks and use their exact
  integer sum as a class label.
* With one full circle, order the path entries first, in fixed path
  order and increasing within a repeated path. The group law fixes
  the total index sum modulo $N$. Choose one integer representative
  of that sum. Lift the circle entries in increasing order with
  spread less than $N$. Moving the first to the end and adding $N$
  to it increases the sum by $N$, so there is exactly one such lift
  with the chosen sum. This also works for a single circle entry.

The same rules recover the position of any neighbour. A unit move
preserves the chosen sum and all these ordering conditions, so the
six moves are the permutations of $(0,1,-1)$ in an integer plane
$x+y+z=\sigma$. Each chain fixes one coordinate. Two full circles
used together will be treated separately.

### Width and expansion

For a set of centres let $J$ be the sum of the three inclusive
interval widths, each maximum minus minimum plus one. In a piece
the three projections are intervals by connectedness, so $J\le j$.
Within each class join centres at lattice distance at most two.
Call a component a cluster. Each piece stays in a single cluster
and the unions of closed stars of distinct clusters are disjoint.

In the plane a cluster of $v$ centres uses at least $v+J+3$ distinct
triples in its closed stars. To prove this, add a midpoint on a shortest
path for each distance-two join as needed. For a straight join the
midpoint's closed star is already covered. For a turn at most one
position is new, as seen for endpoints $(0,0,0),(2,-1,-1)$ and
midpoint $(1,-1,0)$. Thus enlarged size minus centre count cannot
increase. The widths stay fixed. The new set is connected by unit
steps, so its projections fill their intervals.

Write $e_1,e_2,e_3$ for $(0,1,-1)$ and its cyclic rotations.
The seven displacements of a closed star form the sum of the
three sets $\{0,e_i\}$. Add these sets in order. Each addition gains
at least one point on every nonempty line in its direction. The
second projection has already grown by at least one and the third
by at least two when used, giving a total gain of at least $J+3$.
Only the original closed stars have to represent actual triples.

## Counting the centres in a box

In each class we will use one function $F$ to establish three facts.

* The class has $12V_c\le F(M)$.
* Each piece satisfies $R_F(v)\le j$.
* The closed stars of each cluster use at least $v+R_F(v)+3$ triples.

In the plane it suffices to show $R_F(v)\le J$ for any subset of
$v\ge8$ centres of the class. Use the box of actual extrema, even
for a disconnected set. Write the widths as $A,B,C$ and $J=A+B+C$.
The number $W$ of integer points in its full plane section satisfies

$$
 W\le AB-\lfloor(A+B-C)^2/4\rfloor,\qquad
 12W\le J^2+3-(3C-J)^2-3(A-B)^2 .                       \tag{3}
$$

Indeed $|A-B|+1\le C\le A+B-1$ since each extreme is attained.
In the convolution of the first two intervals keep the largest $C$
levels. The two triangular tails lose as nearly equal a number of
levels as possible. Expanding gives the second inequality.

If the centres satisfy $x-y\le b$ for integral $b$, put
$d=(U_x-L_y-b)_+$, where $U,L$ denote maxima and minima. Exactly
$d(d+1)/2$ points of the section violate the inequality. For $d>0$
they have $x=U_x-r,y=L_y+t$ with $r,t\ge0$ and $r+t<d$. The two
witnesses attaining $U_x,L_y$ show that both widths exceed $d$ and
the third interval contains $\sigma-U_x-L_y$ with at least $d$ steps
on either side. Hence the entire corner occurs. For two disjoint
corners of total depth at least $t$ we can deduct at least $3t(t+2)$
from $12W$ by Cauchy. For three disjoint corners the deduction is at
least $2t(t+3)$.

### Two corners

Use $F_2(a,J)$ and $t=(J-a+6)_+$ in the following four models.

* **Three path entries.** The increasing ranks $i,j',k'$ are interior
  and successive gaps are at least three, also between paths because
  of the two unused endpoints. Subtract $(1,4,7)$ to obtain
  $0\le x\le y\le z\le a-9$. The corners $x>y$ and $y>z$ are disjoint
  since $U_x\le\sigma/3\le L_z$ for the translated sum $\sigma$.
  Their depths add to at least $J-3-(U_z-L_x)\ge J-a+6$.
  In particular for an $AAA$ class on a single path of length $x$
  use just that path, so $s=x-6$. Taking the peak gives

  $$
   V_{AAA}\le\left\lfloor (x-7)^2/8+1/2\right\rfloor .             \tag{4}
  $$

* **One path entry and two circle entries.** The path of length $l$
  gives width $C\le l-2$. The two circle entries in their ordered lift
  have difference between $3$ and $N-3$. The two opposite corners
  have total depth at least $J-C-N+4\ge J-a+6$, as $l+N\le a$.
* **Two entries on one path and one on a circle.** The path length
  $l$ is at most $N$ since the step is $1/N$, so $l\le a/2$.
  Translate the two interior ranks by subtracting 1 and 4 to get
  $0\le y\le z\le l-6$, and take $x=-y-z$. Their two widths sum to
  $D\le l-4+d$ with $d=(U_y-L_z)_+$. By (3) and this corner the
  deduction from $J^2+3$ is at least $(2J-3D)^2+6d(d+1)$.
  For $t>0$ and $J\le M=3(a-7)/2$ we have $t\le(a-9)/2$, so
  $2J-3D+3d\ge2t+a/2\ge3t+9/2$. Cauchy gives a deduction at
  least $2(3t+9/2)^2/5\ge3t(t+2)$. For $J>M$ use the total
  number of rank pairs instead. It gives

  $$
   12v\le12\binom{l-4}{2}\le3(a-8)(a-10)/2
     \le F_2(a,\lfloor M\rfloor).
  $$

* **Two distinct paths and one circle.** The paths of lengths $u,w$
  lie on the other compact component. Their occupied arcs have total
  length $(u+w-2)/N$ with positive gaps between them, so $u+w\le N+1$.
  The two rank widths sum to at most $u+w-4$, and the remaining
  width is at most that sum minus one. Thus $J\le2(u+w)-9\le a-8$
  by $u+w+N\le a$. Here (3) suffices.

### Three corners

A full circle supporting a triple of its own is a coset closed under
collinear completion. Its size $N$ is at most $h$ by the
[closed-grid bound](threshold-90.md#a-closed-grid-bound), which
requires only $n-N\ge9$. For its three lifted indices $x<y<z<x+N$
the three gaps are at least three. Thus
$x-y\le-3,\ y-z\le-3,\ z-x\le N-3$.
In general for cyclic bounds $x-y\le b,y-z\le c,z-x\le d$ the first
two give $3U_x\le\sigma+2b+c$ and $3L_z\ge\sigma-b-2c$. Hence
$U_x-L_z\le b+c$, ruling out simultaneous violation of those two
bounds in the box. Cycling gives three disjoint corners. Here the
bounds sum to $N-9$, so their depths sum to at least $(J-h+6)_+$.
This gives $12v\le F_3(h,J)$.

## Two full circles

We prove the same three facts with $F_2(a,J)$ for the mixed class.
Here $a=2N$ with $N\ge8$. The only other possible centres use the
single full circle already covered above.

Use the [ordered oval entries](fan-labels.md#a-lift-for-two-circles).
Both components are compact. The repeated one is the oval, by
intersection parity. Order the oval partners $q,r$ by the positive
sign of their determinant with a fixed off-cubic original, using a
continuous periodic homogeneous lift of the oval. Use coordinates
$q,r,-u$ with

$$
 u=q+r,\qquad 3\le d=r-q\le N-3,\qquad
 (q,r)\sim(q+N,r+N).
$$

The third entry is determined by the group law. The orientation
persists along all six actual edges out of a centre, including edges
to neighbours outside the piece. We spell out why the
[order argument](fan-labels.md#order-along-the-three-kinds-of-edges)
still applies on the outermost step. Write $X$ for the off-cubic
original used in the determinant.

* At an oval pivot the moving oval entry traverses a single gap.
  Projection from the pivot identifies the oval with the pencil,
  using the tangent at the pivot. The complementary arc contains
  other grid directions.
* At the pseudoline pivot the two oval entries move in opposite
  single gaps. The separation stays in $[1,N-1]$ since it starts
  in $[3,N-3]$ and changes by at most two. Thus the projection
  reflection has no fixed point on the traversed arcs. The secant
  sweeps an embedded arc, and the other pencil arc contains grid
  directions since the oval supplies at least $N/2$ directions.

In each case the endpoints are consecutive in the **full**
arrangement. The arc containing other grid directions cannot be
their edge. Its complementary open arc therefore contains no
direction to $X$. Nor can either endpoint line contain $X$, since
both are exact triples on the cubic. Hence the determinant keeps
its sign.

### The class bound

Colour all centres positive and their reversals
$\tau(q,r)=(r,q+N)$ negative. Centres of opposite signs have lattice
distance greater than two on the cylinder. Otherwise the closed
stars would meet, assigning opposite signs to the same ordered
pair. In the stars $1\le r-q\le N-1$.

There are $w=N-5$ rows of constant difference $d$, each with $N$
positions modulo the period. If each has at least two uncoloured
positions then the number of positive centres satisfies

$$
 V_c\le K=(N-2)(N-5)/2 .
$$

Otherwise one row has at most one uncoloured position. Its coloured
positions all have the same sign since consecutive positions on
the row are at distance two. Reversal takes them to points of
the opposite sign, so the reversed row $N-d$ must be distinct.
Indeed, on a self-paired row $2d=N$, reversal would translate
$q$ by $N/2$ and flip the colour of each coloured site. At least
$N-2$ columns of constant $q$ have opposite signs at these two rows.
Each such column has at least
two uncoloured positions in between, by the unit steps in that column.
This gives more than $2w$ uncoloured positions and again proves the
bound. For $s=2N-6$ and $M=3N-21/2$,

$$
 F_2(2N,M)/12=K+13/8,\qquad
 F_2(2N,\lfloor M\rfloor)=F_2(2N,M)-1/2 .
$$

Thus $R_F(V_c)\le\lfloor M\rfloor$.

### Paired rows in a finite lift

For a piece or cluster lifted injectively to the plane write $A,B,C$
for the widths of $q,r,u$, and $D=A+B,\ J=D+C$. We need only consider
$s<J\le M$, by (3) and the class bound. If $C\le N-2$ the two opposite
corners have total depth at least $D-N+4\ge J-s$, as before.

Suppose $C>N-2$. Put $b=N-2$ and $T=b+w-D$. Then
$0<M-J<T\le w$, using $C\le D-1$. Let $n_d$ count centres of the
lift on row $d$. For two nonempty rows $d,d'=N-d$,

$$
 n_d+n_{d'}\le\min\{b,D-|2d-N|\}.                       \tag{5}
$$

For the first bound reverse the second row onto the first. The two
signs require at least two intervening empty positions on the circle.
For the second, intersect the two index intervals using $r=q+d$.
If their midpoints differ by $c$ in the order $r$ minus $q$, a
nonempty row has $n_d\le D/2-|d-c|$. Adding gives (5), also when
the middle row is paired with itself.

If one row is empty the other has at most $\lceil C/2\rceil$ centres
by the parity of $u=2q+d$. The deficit from $b$ is then at least
$T/2$, since $D\ge C+1$ and $b=w+3$. Consequently for $i=d-3$ the
deficit in either case is at least

$$
 \min\big\{(T-1-2\min(i,w-1-i))_+,\,T/2\big\}.
$$

For $0\le t\le w$ the sum of the first expression alone with $T$
replaced by $t$, over $0\le i<w$, is

$$
 L(t)=\max_{0\le l\le\lfloor w/2\rfloor,\ l\in\mathbb Z}2l(t-l)
 \le t^2/2 .
$$

This follows by summing from both ends. For integer $T$ the value
is $\lfloor T^2/2\rfloor$. Truncating at $T/2$ subtracts $L(T/2)$.
Counting each pair twice now gives

$$
 K-v\ge \tfrac12\big(L(T)-L(T/2)\big)
 \ge 3T^2/16-1/4
 \ge (M-J)^2/6-13/8 .
$$

Thus $12v\le F_2(2N,J)$, proving the required width bound.

### Lifts and winding

Lift a piece along its edges and a cluster along its joins of distance
at most two. The shortest nonzero period has length $2N>4$, so each
short displacement is unique. If every closed walk has zero displacement,
summing along paths gives a finite injective lift. For a cluster even
its enlarged set projects injectively. An overlap with a nonzero
translate would give two centres at distance at most two on the cylinder.
Their join would close a walk with nonzero displacement. Thus we can
use the plane expansion for the cluster and $J\le j$ for the piece.

A winding walk in a piece changes both ordered indices by the same
nonzero multiple of $N$. Its indices $q,r,u$ visit all $N,N,2N$
residues respectively, and each chain fixes one such label. Hence
$j\ge4N$. For a winding cluster, fill the midpoints on the cylinder
as in the plane expansion. The resulting unit-step walk visits all
$2N$ residues of $u$. Each row of constant $u$ is an infinite line
on the cylinder. Its finite occupied part has an outside neighbour
at each end. Thus the original cluster has at least $4N$ outside
neighbours. Both estimates suffice since $\lfloor M\rfloor+3\le4N$.

## Combining two contributions

Fix one function $F=F_{\alpha,s}$. We use integer widths and sizes
when $p$ is an integer. For (1) we also use the real version, in
which sizes and widths may be real and $R_F$ takes its minimum over
real $J\ge9$. In either version use $J=R_F(v)$ in place of a piece's
$j$. This can only increase its contribution.

Write $x=2p-9,\ L=M-p/\alpha$ and set

$$
 H(J)=(J-9)(J-x)=(J-p)^2-(p-9)^2,\qquad
 G(J)=F(J)-2pJ+18p-84 .
$$

Then $2B_p(v,J)\le G(J)\le H(J)$. Up to $s$ we have $G=H$.
Beyond $s$, $G$ is a downward quadratic with leading coefficient
$-\alpha$ and vertex at $L$. A positive item with $v\ge8$ has
$J>9$ and hence $J>x$. If $s\le p+3$ then $L\le s\le x$,
so $G$ decreases beyond $x$ starting at $G(x)\le H(x)=0$.
Thus $s>p+3$ and $L>s$.

In particular $a-9>p$ whenever there is a positive piece. For an
actual piece we can also take the integer bound at $p=12$ since
$j>9$. If $a\le22$, both width bounds are dominated by $F_3(22,J)$.
For $J>15$ at that price, $G(J)=8-(J-17)^2$ for this larger function.
A positive doubled contribution would be at least twelve by integrality,
which proves $a\ge23$. At any integer price a positive item has
$J\ge17$ and $v\ge24$, since $J=16$ permits at most 21 centres.

**Merger.** Take two positive items $(v_i,J_i)$, $v_i\ge8$, and
write $V=v_1+v_2,\ Y=J_1+J_2,\ B=B_p(v_1,J_1)+B_p(v_2,J_2)$.
Require $12V\le F(M)$ only if $Y\ge L+p$. We can replace the two by
one positive item of size $8\le v'\le V$ with

$$
 R_F(v')\le Y-p,\qquad B_p(v',R_F(v'))\ge B .            \tag{6}
$$

Let $\epsilon=1$ in the integer version and zero in the real version.
It suffices to find $9<J'\le Y-p$ with $G(J')\ge2B+11\epsilon$.
Take $v'=\min(V,F(J')/12)$, rounding down in the integer version.
If $v'=V$, the gain over $B$ at width $J'$ is at least $p^2-9p+42$.
Otherwise the loss from $G(J')$ in doubled units is at most
$11\epsilon$. Our choices have $J'>15$, so positive contribution
gives $v'>8$. Reducing the width to $R_F(v')$ finishes the merger.

* If $Y\ge L+p$, take $J'=L$, rounded down in the integer version.
  From $12V\le F(M)$ and $G(L)=F(M)-2pM+p^2/\alpha+18p-84$ we get

  $$
   G(L)-2B\ge (2-1/\alpha)p^2-18p+84\ge(p-9)^2+3\ge12 .
  $$

  For integer $p$ the vertex is integral or half-integral and rounding
  it down costs at most $1/2$.
* If $Y<L+p$ and $Y<s+x$, take $J'=Y-x+\epsilon\le s$. Both original
  widths are below $s$. Put $a_i=J_i-x>0$. Then

  $$
   H(J')-H(J_1)-H(J_2)
   =2a_1a_2+\epsilon\big(2a_1+2a_2+1+x-9\big).
  $$

  This is positive and in the integer version at least 13.
* Otherwise $s+x\le Y<L+p$. Take $J'=Y-p$. Let $J_1\ge J_2$,
  $A=\max(s,J_1)$ and $b=Y-A$. Since $L+p<2s$, we have $x\le b\le s$.
  If both widths are at most $s$, convexity of $H$ allows us to
  push the larger one to $s$. Thus $2B\le G(A)+H(b)$ in either case.
  Now $s\le A<J'<L$ and $\alpha(L-J')\ge\epsilon$. Hence

  $$
   G(J')-G(A)=\alpha(b-p)^2+2\alpha(L-J')(b-p)
   \ge H(b)+(p-9)^2+2\epsilon(p-9).
  $$

  The excess over $H(b)$ is at least $11\epsilon$.

## Charging the classes and the curve

For (2), first combine all pieces within each cluster, using the
class's own function $F$. The sum of sizes never increases and
the class has at most $F(M)/12$ centres. The final size is at most
the original cluster size, so by monotonicity of $R_F$ its weight
$v'+R_F(v')+3$ is paid by the cluster's closed stars. Distinct
clusters have disjoint enlarged sets. Now combine the clusters
within each class. By (6) their total weight cannot increase either.
Finally replacing $R_F$ by the smaller $R$ reduces the weights and
increases the price bounds. This proves (2).

For (1) use the real version with the same $F=F_3(a,J)$ for all
classes. It dominates both earlier functions. Combine within
clusters as above. We can now combine across the whole curve.
In fact only the case $Y\ge L+p=M$ needs the extra size hypothesis
in (6). At that point the two weights already give

$$
 V+Y+6\le t(S)\le \frac{a(a-3)+6}{6}=\frac{F(M)}{12}+M+6 .
$$

The middle inequality is the
[smooth-set bound](cubic.md#a-short-check-of-the-smooth-upper-bound-at-the-sizes-used),
applicable since a positive piece requires $a\ge23$. Each merger
preserves the weight bound, so the hypothesis holds whenever needed.
The last item contributes at most $G(L)/2$ since $G$ increases on
its positive part up to $L$ and decreases thereafter. Substituting
$s=a-6$ and $\alpha=1$ gives $G(L)/2=C_p(a)$, as claimed.
