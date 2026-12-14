# Slopes of the three real roots in a split class

Consider a [split class](fan-labels.md#actual-segments-and-classes)
on a smooth real cubic with two real components. We bound exact
triples at one exterior point when the two grids are not closed
under completion. The proof uses variation of the real roots and
does not require an intersection bound for a translated curve.

Write $Q$ for the full grid of $N$ originals on the oval, based on a
subgroup $H$ of order $N$ on the identity component. We use the
smooth group law, in which the collinear sum is $\kappa$ with
intersection multiplicities. Write
$P_0=\kappa-Q-Q$ for the resulting grid on the pseudoline and
$P\subset P_0$ for $x$ consecutive grid points which are originals.
Let $R_0=\kappa-P_0-P_0$ and suppose $R_0\ne P_0$.
Other originals are allowed. Fix an original $X$ off the cubic.

Define the following counts of distinct exact triples through $X$.

* $p$ counts two originals of $P$.
* $q$ counts two originals of $Q$ or one original from each of
  $P,Q$.
* $d$ counts the latter mixed triples only.

For two points of $P$ the third root on the cubic belongs to $R_0$,
and is distinct from them. For two points of $Q$ the third root
belongs to $P_0\setminus P$ by exactness. A mixed triple necessarily
has an oval tangency. Indeed its remaining root is also in $Q$ and
cannot be a distinct original. In particular $q$ counts only
directions of type $QQP$ on the cubic, including such tangent limits.
Every direction counted by $p$ has three distinct pseudoline roots.

The elementary bounds are
$$
 d\le2,\qquad 2p+d\le x,\qquad 2q-d\le N,\qquad q-d\le N-x.
$$
Each pseudoline point for a direction counted by $q-d$ is a different
unoccupied position relative to $P$. If $p>0$, the following stronger
bounds hold
$$
\begin{aligned}
 3p+q &\le N+6,\\
 3p+8q &\le 2N+27+d,\\
 4q &\le N+4+d,\qquad 5q\le N+9+d,\qquad 6q\le N+18+d.
\end{aligned} \tag{1}
$$
If also $q>d$, then
$$ 3p+d\le x+6,\qquad 8q\le 2N-x+21+6d. \tag{2} $$
The proof below uses the cyclic order on the pseudoline. In fact
only (2) needs the consecutive positions hypothesis on $P$.

## Projection and its real intervals

A line has at most two oval intersections counted with multiplicity.
The pseudoline accounts for at least one, since a projective line
and the pseudoline have nonzero mod-two intersection number. Every line through a point inside the disk bounded by the oval has
two distinct oval intersections, since a projective line cannot lie
entirely in this disk. Both intersections are then transverse, and
no such line has three pseudoline intersections. Assume henceforth $p>0$, so $X$ is outside this disk.

Projection to the pencil at $X$ restricts to a continuous map of the
oval which extends over its disk. Thus its restriction to the oval
lifts to a real interval in the universal cover of the pencil circle.
Every direction in the interior of the lifted image has at least two
preimages on the oval, one on each of two arcs joining the minimum
to the maximum. The interval cannot have length greater than one
period, for that would supply four points in one direction. Equality
would give two tangencies on one line and is impossible as well.
Hence the directions meeting the oval form exactly one closed
interval, bounded by two simple tangencies. Its open part will be
called the oval interval.

Choose homogeneous coordinates with $X=(0:1:0)$ and depress the cubic
in the middle coordinate. After rescaling its equation becomes
$$ C(u,y,v)=y^3-3a(u,v)y+2b(u,v)=0 $$
with $a,b$ homogeneous of degrees two and three. Off the zero set of
$\Delta=a^3-b^2$ a direction $(u:v)$ has three distinct real roots
precisely when $\Delta>0$. At a triple root $a=b=0$, smoothness
forces $b$ to have a simple zero locally, so $\Delta<0$ on both
punctured sides. At an ordinary double root $\Delta$ has a simple zero. Indeed in a local parameter $t$ the double root $y_0$ satisfies
$a=y_0^2$, $b=y_0^3$, and
$\Delta'=-y_0^3 C_t(t,y_0)\ne0$ by smoothness.
The simple oval tangencies give both signs. Since $\Delta$ has
degree six, the three-root locus consists of at most three open
intervals with disjoint closures. One is the oval interval.
Call the others the pseudoline intervals. There are one or two of
them since $p>0$.

The set $a>0$ is connected on the projective pencil, possibly the
whole circle, and contains every closed three-root interval. Choose
an affine pencil chart by removing a point with $a\le0$ if possible,
or a point in a complementary open gap if $a$ is positive everywhere.
In that chart all the closed intervals are finite, and $a>0$ on the
whole span from the first to the last. Write $t$ for the affine
pencil parameter and $y_1<y_2<y_3$ for the ordered fibre roots in a
three-root interval.

The two endpoint collisions on the oval interval involve the same
pair of roots, by their components. On each pseudoline interval the
two collisions involve **different** pairs. Otherwise the closed
traces of the colliding pair would be two embedded arcs with common
endpoints and disjoint interiors. They would form a circle inside
the pseudoline, necessarily the entire pseudoline. That leaves no
place for the third root. Here different directions cannot share a
point of the cubic since $X$ is off it. In particular in a
pseudoline interval the closed traces join to give a single proper
subarc of the pseudoline. The trace of $y_2$ runs between the traces
of $y_1$ and $y_3$.

## The critical point count

On the chosen span put
$$ F(t)=b(t)/a(t)^{3/2}. $$
On a three-root interval $|F|<1$. The signs at its endpoints record
which pair coalesces, as follows by dividing the root equation by
$a^{3/2}$ and using the normalized roots $z_i=y_i/\sqrt a$. Thus
the two endpoint signs agree on the oval interval and are opposite
on each pseudoline interval. On each finite gap between successive
three-root intervals $|F|\ge1$, so its two endpoint values agree.

The numerator of $F'$ up to a nonzero scalar is
$$ 2ab'-3a'b, $$
of degree at most three by cancellation of the leading terms. It
is not identically zero since $F$ takes opposite values on the
ends of a pseudoline interval. Rolle's theorem accounts for one
zero in every finite gap and another in the oval interval.
If there are three intervals this uses all three. If there are
two, at most one extra zero counted with multiplicity is available.
On the oval interval $F'$ has opposite signs close to the two
ends. On a pseudoline interval it has equal signs close to the
two ends. This follows from $|F|<1$ and simple endpoint zeros of
$\Delta$. The number of interior zeros counted with multiplicity
must therefore be odd on the former and even on the latter.
The one extra zero cannot increase either count. It follows that

* $F$ is strictly monotone on each pseudoline interval.
* $F$ has exactly one interior critical point on the oval interval
  and is strictly monotone on either side.

## From real roots to group increments

For a homogeneous lift $w$ of a point of the cubic define the
differential $\omega$ by
$$ w\times dw=\omega\,\nabla C(w). $$
Both sides have the same scaling with a change of lift. The two
vectors are proportional by Euler's identity and the tangent
condition. Smoothness makes this a nonvanishing differential.
An invertible linear coordinate change multiplies it by a nonzero
constant, by the determinant formula for the cross product. In an
affine pencil chart $w=(t,y,1)$ we have $\omega=dt/C_y$.

Here is a verification that this is a uniform group coordinate.
Move any fixed point of the cubic to $(0:1:0)$. The residual fibre
equation in $y$ is then quadratic for generic $t$. Its two simple
roots give opposite values of $1/C_y$. Thus the reflection at the
fixed point pulls $\omega$ back to $-\omega$, first away from
exceptional directions and then everywhere by continuity. The
residual quadratic has distinct finite roots on an open set, since
projection from a smooth point has degree two in characteristic
zero. Composing
reflections gives all translations. Therefore $\omega$ is translation
invariant. Integration gives the group parameter on each component
up to a common scale and choice of origin, and translation identifies
the two periods. Scale so that each complete grid has period $N$
and adjacent grid points are one unit apart.

In the chart based at the exterior point the outer roots have
positive derivatives in this parameter and the middle one negative,
after a common choice of sign. By the derivative of a monic
polynomial at a simple root, the positive derivatives sum to the
absolute value of the negative one. The first positive derivative
as a fraction of this sum is
$$
 \frac{1/C_y(t,y_1)}{1/C_y(t,y_1)+1/C_y(t,y_3)}
 =\frac{y_3-y_2}{y_3-y_1}
 =\frac{z_3-z_2}{z_3-z_1}. \tag{3}
$$
For $z_i^3-3z_i+2F=0$ we have $z_1<-1<z_2<1<z_3$.
Differentiation with respect to $F$ shows that $z_1,z_3$ decrease
strictly while $z_2$ increases strictly. Thus $z_3-z_2$ decreases
and $z_2-z_1$ increases. The ratio in (3) decreases strictly as a
function of $F$.

On any closed gap between successive marks the two positive group
increments $a_1,a_3$ give a ratio $a_1/(a_1+a_3)$ realized by (3)
at an interior point, by Cauchy's mean value theorem on real lifts.
This also works at a tangent endpoint, since continuity up to the
endpoint suffices. The open gaps are pairwise disjoint. Hence a
fixed ratio of the two positive increments occurs at most once in
a pseudoline interval, and at most twice in the oval interval.
The order of the two roots in this assertion is fixed by the
affine chart throughout the interval.

## Pseudoline occupancy

At a mark counted by $p$ the three grid residues modulo one in
the pseudoline parameter are a permutation of $0,0,\rho$, with
$0<\rho<1$ the offset of $R_0$ from $P_0$. In a gap between
successive such marks at least one root stays at residue zero at
both ends. So at least one absolute increment is a positive
integer. The middle increment in absolute value $j=a_1+a_3$
is at least one. If $j=1$, the two positive increments must be
$\rho,1-\rho$ in some order. This gives at most two gaps in
each pseudoline interval, by the ratio bound. Each remaining
gap has $j>1$ and its middle-root path passes an extra grid point
of $P_0$ in its open interior.

For each of the at most two intervals with marks allow one initial
mark and two short gaps. The $p$ marks and their extra middle-root
positions therefore use at least $2p+(p-6)=3p-6$ distinct positions
of $P_0$. Each extra position projects strictly between two of the
marks, so cannot have been counted in another gap or at any mark.
The $q$ marks on the oval interval use $q$ more distinct positions
of $P_0$. This proves the first bound in (1).

If $q>d$, cut the pseudoline at the pseudoline point of a direction
counted by $q-d$. It lies outside $P$ and outside every closed
pseudoline interval trace. The $x$ positions of $P$ are consecutive
in this cut order. At each pseudoline mark the middle root lies
in the closed segment spanned by $P$. Indeed it is either itself
in $P$ or lies between the other two roots, by the trace order
proved above. The same is true throughout each middle-root gap,
since its injective path misses the cut point and joins two points
in this segment. Thus the
$3p-6$ positions counted above lie in $P$, and so do the $d$
additional mixed marks. This proves the first bound in (2).

## Counting both components

On the oval interval one outer root is on the pseudoline throughout,
and the two others are on the oval. In each of the $q-1$ gaps
between marks let $a,b$ be respectively the positive increments
on the pseudoline and the oval. The opposite oval increment is
$-(a+b)$. All three increments are integral since the endpoints
of each path are in the corresponding grid. The same ordered
ratio $a:b$ occurs at most twice.

The marks occupy $q$ pseudoline positions and $2q-d$ oval positions.
Each open gap uses $a-1$ extra pseudoline positions and
$2b+a-2$ extra oval positions. All are distinct by projection.
The combined extra cost is $2(a+b)-3$. Cost one occurs at most
twice, cost three at most four times, all other costs are at least
five. Thus the combined extra cost is at least $5(q-1)-16$.
Adding $3p-6$ gives $3p+8q\le2N+27+d$.

For the oval alone, costs $2b+a-2$ equal to one, two, three occur
at most two, two, four times respectively. Comparing to baseline
costs two, three and four gives the three remaining bounds of
(1). If $q=0$ all of these inequalities follow directly from
$3p\le N+6$.

Finally suppose $q>d$. Cut the pseudoline at a point of $P$
used by a mark counted by $p$. This point lies outside the oval
interval trace. The $q-d$ positions in the complement of $P$ then
occur consecutively in the oval interval's mark order, since all
mixed marks use positions of $P$. In their $g=q-d-1$ inner gaps
we have $\sum a\le N-x-1$. The ratio count gives
$\sum(a+b)\ge4g-8$ using costs two and three. Hence
$$
 \sum_{\rm inner}(2b+a-2)
    \ge 6g-16-(N-x-1).
$$
The remaining $d$ gaps each cost at least one on the oval.
Adding $2q-d$ at the marks gives $8q\le2N-x+21+6d$, as claimed.
