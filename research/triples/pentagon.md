# A projective obstruction around one ordinary corner

This local lemma works in an arrangement of real projective lines in
which each supporting line has at least 15 vertices. A regular point
has three supports. A G point is regular, every neighbor is regular
and all sectors are triangles. All remaining points are D.

## The single shape to rule out

Suppose the failed face at an ordinary point $X$ is the quadrilateral
$XWYZ$. Its other three faces are the triangles $XWA,XAB,XBZ$ in
that order. In particular $W,X,B$ and $A,X,Z$ are consecutive on their
respective lines. Suppose $W,A,B,Z,Y$ are regular, and the only D
neighbors at each of them are its two neighbors in the cycle
$W,A,B,Z,Y$ and also $X$ when incident. We show this is impossible.

The assumption is exactly the last case in [the ordinary corner
argument](ends.md#paying-the-last-half-discounts). It is stronger than
just having one ordinary corner. We make no assumption that other
nearby D points on a larger ring are absent.

Index the six entries of the list $C=(W,A,B,Z,Y,Y)$ cyclically from
zero. For $i=0,1,2,3,5$, let $V_i$ be the exterior triangle apex
over $C_i C_{i+1}$. These triangles exist because a G neighbor next
to that edge forces its sector triangular. Write $T_i$ for the middle
G neighbor at $C_i$ for $i=0,1,2,3$. At $Y$ write the four G neighbors
in order as $V_3,T_4,T_5,V_5$. The first ring consists of
$$T_0,V_0,T_1,V_1,T_2,V_2,T_3,V_3,T_4,T_5,V_5.$$
All these vertices are G. Only local distinctness is needed.

Use $PQ$ for the supporting line through two vertices and $\cap$ for
the intersection of two distinct supports. Opposite rays are three
positions apart in each regular star. At each $V_i$ the four consecutive
neighbors $T_i,C_i,C_{i+1},T_{i+1}$ put $V_i$ on $T_i T_{i+1}$.
At the five inner regular stars the same rule gives
$$
\begin{array}{lll}
V_0=WY\cap AB,& V_1=WA\cap BZ,& V_2=AB\cap YZ,\\
V_3\in BZ,& V_5\in WA,& V_3,Y,V_5\text{ collinear},\\
T_0,T_2\in WB,& T_1,T_3\in AZ,&
T_4\in WY,\quad T_5\in YZ .
\end{array}
$$

## An independent outer consistency test

For each edge $T_i V_i$ and $V_i T_{i+1}$ denote its exterior
triangle apex by $P_i,Q_i$, respectively. Let $D_i=P_i Q_i$.
At $V_i$ the two new neighbors lie on the continuations of the two
inner edges in reverse order. At $T_i$ the exterior apex lies on
the continuation of the other ring edge. This gives the following
explicit list. In the missing slot use the actual edge $T_4T_5$.

| $i$ | $P_i$ | $Q_i$ |
|---:|---|---|
| 0 | $V_5T_0\cap AB$ | $V_1T_1\cap YW$ |
| 1 | $V_0T_1\cap BZ$ | $V_2T_2\cap WA$ |
| 2 | $V_1T_2\cap YZ$ | $V_3T_3\cap AB$ |
| 3 | $V_2T_3\cap V_3Y$ | $T_4T_5\cap ZB$ |
| 5 | $T_4T_5\cap WA$ | $V_0T_0\cap V_5Y$ |

For $i=0,1,2,3$ the neighbor of $T_i$ opposite $C_i$ lies on both
$D_{i-1}$ and $D_i$. Indeed at $P_i$ the three triangles next to
$T_i,V_i$ give four consecutive rays, to that opposite neighbor,
$T_i,V_i,Q_i$ in order. The first and last are opposite because
$P_i$ is regular. Apply the same argument at $Q_{i-1}$. Neither outer
apex has to be G. Consequently
$$E_i=\det(D_{i-1},D_i,C_iX)=0\quad(0\le i\le3). \tag{1}$$
Every intersection in the list is between distinct supports. At the
relevant outer triangle its two sides are precisely those supports.
The pair defining $D_i$ consists of two distinct neighbors of $V_i$.

## Coordinates without a genericity assumption

No three of $W,A,B,Z$ are collinear, since each triple includes
one of the opposite pairs through $X$. Use their projective frame to
write
$$
 X=(0,0,1),\ W=(1,0,1),\ A=(0,1,1),\ B=(-1,0,1),\ Z=(0,-1,1).
$$
Set $Y=(u,-v,k)$, retaining the possibility $k=0$ for now.
Here $uv\ne0$ because the edges at $W,Z$ would otherwise coincide
with their edges to $X$. We have $V_1=(-1,1,0)$.
The four vertices $V_5,W,A,V_1$ are consecutive on $WA$, in this
order. Removing $V_1$ from this projective line leaves the affine
order. Thus $V_5=(1+d,-d,1)$ with $d>0$. Likewise $V_3=(e,-1-e,1)$.
Neither is $V_1$. The condition at $Y$ is
$$d(k+u-v)+e(k-u+v)+k-u-v=0.$$

Take $T_1=(0,1,t)$, possible since it differs from $X$.
Then $T_2=(1,0,t)$, with $t\ne\pm1$. By the ring incidences
$$
\begin{aligned}
 V_0&=(u-v-k,-2v,k-u-v),& V_2&=(-2u,v-u-k,u+v-k),\\
 T_0&=(u-v-k,0,k+2tv-u-v),& T_3&=(0,v-u-k,2tu+u+v-k),\\
 T_4&=YW\cap T_3V_3,& T_5&=YZ\cap T_0V_5 .
\end{aligned}
$$
Use cross products in the displayed order in the table. Put
$F(h)=h((u+v)^2-k^2)+(u-v)^2-k^2$. Direct expansion gives
$$
\begin{aligned}
E_1&=2(t^2-1)(k+tv-u)(-kt-k+tu-3tv+u+v)F(d),\\
E_2&=-2(t^2-1)(-k+tu+v)(kt-k+3tu-tv+u+v)F(e).
\end{aligned}
$$
The two linear factors after $t^2-1$ in the first expression would
respectively force $T_0=W$ or $T_0=T_2$. In the second they would
force $T_3=Z$ or $T_3=T_1$. These are impossible among the consecutive
vertices $T_0,W,X,B,T_2$ and $T_1,A,X,Z,T_3$. Hence $F(d)=F(e)=0$.
If $(u+v)^2=k^2$, then also $(u-v)^2=k^2$, contradicting $uv\ne0$.
We get $d=e$ and $u+v=(1+2d)k$. This excludes $k=0$ by the very
same nonvanishing condition.

Scale $Y$ to $k=1$, take $u=d+U,\ v=d+1-U$, and obtain
$$U^2-U+d^2(d+1)=0.$$
In particular $4d^2(d+1)\le1$ and $0<d<1$. For the remaining two
equations halve the representatives of $V_0,V_2,T_0,T_3$ just
displayed. Define $p(t)=E_0/(t-1)$ and $q(t)=E_3/(t+1)$.
Both are polynomials of degree at most four after reduction by the
quadratic for $U$. These divisions are exact and lose no permitted
root.

## A small determinant with a fixed sign

Let $M$ be the four by four coefficient matrix in increasing powers of
$X',Y'$ of
$$\frac{p(X')q(Y')-q(X')p(Y')}{X'-Y'}.$$
A common root $t$ would put $(1,t,t^2,t^3)$ in its kernel. But the
following identity holds modulo $U^2-U+d^2(d+1)$.
$$
\begin{aligned}
\det M={}&2^{32}d^{67}(d+1)^{45}(d-1)(2d+1)\\
&\cdot(d^3-2d+2)(d^3-d^2+d+1)
 (4d^5+11d^4+10d^3+8d^2+7d+3).
\end{aligned}
$$
For $0<d<1$ this is strictly negative. The two cubics are positive
by writing them as $d^3+2(1-d)$ and $d^3+d(1-d)+1$.
This contradicts (1).

The [first computation](check_pentagon.py) proves both homogeneous
identities over the integers in six variables and the final identity
by polynomial multiplication, reducing every $U^2$. It retains all
59 nonzero coefficients of the degree-125 determinant.
The [independent computation](audit_pentagon.py) uses the eight by
eight Sylvester matrix instead. Its rows encode the first four shifts
of the two quartics. A common root would likewise annihilate all rows.
This script reverses the representatives of some lines, which has
no effect on the determinant because each polynomial occurs four times.

For completeness, assign weight two to $d$ and three to $U$. Reduction
of $U^2$ never increases weight. The four lines $D_0,D_2,D_3,D_5$
have weights at most $8,8,27,27$ respectively, using $T_4,T_5$ of
weight at most eight. They have degrees in $t$ at most $2,2,3,3$.
Thus each comparison has weight at most 35 and degree at most five
in $t$. After exact division by $t\pm1$ the Sylvester determinant has
weight at most 280. Its two coefficients in the basis $1,U$ have
degree at most 140 in $d$. Agreement at 141 distinct integer arguments
proves the identity. No choice of a real root of the quadratic is
made when doing these computations.

The ring calculation and local geometric argument are separate.
A successful polynomial check alone does not imply that the indicated
intersections occur in an arbitrary arrangement.
