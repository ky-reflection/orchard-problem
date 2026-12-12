# Two complete orbits and a cut in the pencil

Use the [integral strip and class labels](merging-research.md#steps-and-labels)
with distinct complete cosets $P,Q$ of $H=\langle h\rangle$, each of
order $N$, and multiset $P,Q,Q$. Assume there is a strip with pivot
$q\in Q$. Then the cubic is smooth with two real components, $Q$ lies
on the oval, $P$ on the other component, and $h$ is a step to the next
point in the cyclic order of $Q$ on the oval, up to reversal.

If there is any original point $x$ off the cubic, the mutual graph on
the **occurrences** at $Q$ is bipartite. In particular this holds on
the single users. Repeated occurrences of one user may have different
colours.

## Projection and the two grids

The central columns of the strip have partners
$$r_j=r_0+jh\in Q,\qquad p_j=p_0-jh\in P$$
after choosing the sign. There are at least six columns, and the
directions occur consecutively in the projective pencil at $q$.
In particular $N\ge 6$.

We recall the elementary topology needed here. In the singular case
projection from the singularity identifies the smooth real locus with
a projective line minus the real tangent directions at that singularity.
There are at most two components. In the nonsingular case the real
locus consists of circles, at most two. Indeed there is exactly one
component of odd intersection parity with a generic line, since the
degree is odd and two noncontractible loops in the projective plane
must meet. Two ovals are impossible since a transverse line meeting both
would have at least four intersections. Such a line is obtained by
perturbing a line joining points of the two ovals.

The identity component of the smooth real group is a circle here.
Indeed it contains $2h\ne0$ of finite order. A connected one-dimensional
Lie group is the line or a circle, as is seen by taking its exponential
map from the line. Thus all components are circles, coordinatized by
translates of $\mathbb R/\mathbb Z$. This excludes singularities with
real tangent directions, while a solitary real node still allows the
one-circle case below.

Projection from $q$ extends at $q$ by the tangent. Its fibres on the
smooth real locus are the orbits of
$$J(z)=\kappa-q-z,$$
where $\kappa$ is the collinear sum. Indeed the residual intersections
after removing one copy of $q$ are $z,J(z)$, with multiplicity. A line
through $q$ and the singularity has no further smooth intersection.
In particular $J$ exchanges $P$ and $Q$. On a component preserved by
$J$ the projection is the quotient by a reflection, hence an embedded
closed interval in the pencil. Images of two preserved components are
disjoint. If $J$ exchanges components, projection on either component
is a homeomorphism onto the pencil, by compactness and injectivity.

**Suppose first that $J$ preserves the components.** If $h$ switches
components, the columns alternate between two disjoint intervals,
impossible in a consecutive run of six distinct directions. Otherwise
$P,Q$ are on the same circle. Use coordinates modulo $N$ on it, with
$H$ acting by integer translations and $J(t)=-t$. Choose the orientation
so that $Q=\alpha+\mathbb Z$ with $0<\alpha<1/2$ modulo $N$. Equality
at either end would give $P=Q$.

Order the $N$ projected directions by the representatives in $[0,N/2]$.
All $N$ are arrangement vertices, including the direction with $r=q$,
since $J(q)\in P$ is an original point different from $q$. The $Q$
coordinates of their preimages, in this order, are
$$\alpha,\ \alpha-1,\ \alpha+1,\ \alpha-2,\ \alpha+2,\ \ldots.$$
The $k$th difference is $(-1)^k k$ for $1\le k\le N-1$. Consequently
an internal triple is in arithmetic progression only if $N\mid 2k+1$
for $1\le k\le N-2$. There is at most one such triple, even allowing
reversal of the order. The strip follows this list consecutively in
one orientation, possibly wrapping from one end to the other. Of its
at least four successive triples, at most two can use that wrap. The
others give at least two distinct internal arithmetic progressions,
a contradiction.

**Thus $J$ exchanges components.** In particular $q$ is on the oval.
Indeed a generic line through $q$ meets its component twice including
$q$ and the other component once, determining their intersection
parities. If $h$ switches components, the oval contains $N/2$ points
from each coset. These two disjoint translates of $\langle 2h\rangle$
alternate around it. Along the strip the oval partners alternate between
$r_j$ and $p_j$. All grid points on the oval project to arrangement
vertices, using $J(q)$ at $q$ as above. By the homeomorphism their order
is followed consecutively. Hence the first and third oval partners,
and likewise the second and fourth, differ by the same directed step
of the half-size grid. The two differences are $2h$ and $-2h$, forcing
$4h=0$, impossible. Thus $h$ preserves components and $Q$ lies entirely
on the oval. The same homeomorphism proves adjacency of the $h$ step.

## The external point

Choose a continuous nonzero homogeneous lift on the oval, possible
because the oval is contractible in the projective plane. Fix a lift
of $x$. Colour a strip at $q$ by
$$\operatorname{sign}\det(q,r_j,x).$$
The direction $qx$ is an arrangement vertex and cannot coincide with
a central column, since each column is regular and already contains
three original points on the cubic. Between two consecutive partners
use the arc corresponding to the actual pencil edge. It avoids $q$
because the tangent direction represented by $q$ is also an arrangement
vertex. It avoids every other zero of the determinant because that
would project to $qx$. Thus the sign is nonzero and constant throughout
the strip. On a mutually recognised $Q,Q$ pair the determinant changes
sign by exchanging its first two arguments. This works for any position
of $x$ off the cubic, including a point inside the oval.

Giving $P$ a third colour now proves the ordinary three-colour rule.
With the same off-cubic hypothesis, the [smaller repeated coset argument](complete-orbits.md#the-smaller-repeated-coset)
also applies verbatim to the two complete orbits. Indeed $t=N\le a/2$,
$\epsilon=0$, and its required bipartition of the single $Q$ users
has just been proved. Hence $M\le(2a/3-8)m$ for $a\ge61$ and $a\ge2N$.
If there is no $Q$ strip there are no mutual pairs in the class.
