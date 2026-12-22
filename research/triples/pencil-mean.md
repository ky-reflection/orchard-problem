# Counting short gaps by the mean value theorem

This is an alternative proof of the finite closed-grid estimate in
[pencil-grid.md](pencil-grid.md#a-finite-closed-grid). For a fixed
exterior point, consecutive marked directions have disjoint open
gaps. Each gap supplies one direction at which a ratio of root
velocities equals the ratio of the two positive jumps. A univariate
sextic bounds the number of such directions. Equal jumps give a
cubic instead.

Only a finite closed grid is considered here. The argument does not
give a bound for intersections of arbitrary translated residual
relations, or for gaps measured in ranks of a nonuniform subset.

## Statement

Let $C$ be a real projective cubic of full degree with no line
component. Write $G$ for its smooth real group, with collinear sum
$\kappa$. Let $H$ be a finite grid of $h$ smooth points closed under
$(p,q)\mapsto\kappa-p-q$, including $p=q$. Fix a real point $E$ off
the cubic. Mark any family of $T$ directions through $E$, each
containing at least two distinct sites of $H$. The third cubic
intersection, possibly repeated, is also a site of $H$.

For every integer $t\ge2$ the estimate is
$$
  2tT\le h+6t-3+t(t-1)(t-2).
$$
In particular $10T\le h+87$. There is no order condition on a short
translation in this proof. The case of no marks is immediate.

## A pencil chart

Use a basis $U,V,E$ of homogeneous representatives. A point on the
line of parameter $v$ has coordinates $U+vV+xE$ up to scaling. The
only point omitted on this line is $E$, which is off the curve.
Writing the defining form as $F$, we have
$$
 F(U+vV+xE)=Ax^3+B(v)x^2+C_1(v)x+D(v),
$$
where $A=F(E)\ne0$, and the remaining coefficients have degrees at
most one, two and three. Set
$$
 s=3Ax+B,\qquad P=B^2-3AC_1,\qquad
 Q=2B^3-9ABC_1+27A^2D.
$$
The depressed polynomial satisfies
$$
 s^3-3Ps+Q=27A^2 F(U+vV+xE).
$$
It has no polynomial root of degree at most one. Indeed such a root
would give $x=a+bv$, and the entire projective line spanned by
$U+aE$ and $V+bE$ would lie on the cubic.

For any real $k$ admitting a real solution of $d^3 k-3d+1=0$,
the polynomial $Q^2-kP^3$ is nonzero. Otherwise $Q\ne0$ by the
no-root condition, and $P\ne0$. The equality forces $P\mid Q$ by
unique factorization. Writing $Q=PR$ gives $R^2=kP$ and
$\deg R\le1$. Now $dR$ is a forbidden root. In particular this
works for $k=4$ with $d=-1$.

The discriminant has the sign of $\Delta=4P^3-Q^2$. In homogeneous
direction coordinates this is a nonzero form of degree six. Three
distinct real roots occur exactly at $\Delta>0$. At a marked
direction with $\Delta=0$ the two distinct sites are smooth, so
there is a simple and a double root. At the double root $u$ one
has $P=u^2$, $Q=2u^3$, $u\ne0$. The partial derivative in the
direction parameter is nonzero by smoothness. Thus
$$
 \Delta'=-4u^3(Q'-3uP')\ne0.
$$
Such a mark is the end of just one positive interval.

Begin with a chart omitting an unmarked direction. If the
discriminant is positive everywhere in this chart, use one interval.
Otherwise choose a finite parameter $v_0$ with nonpositive
discriminant. If this is a marked zero, replace it by a nearby
negative direction, which exists by the simple-zero observation.
Now omit this unmarked direction by replacing $(U,V)$ with
$(V,U+v_0V)$. The coefficient of degree six in the new discriminant
is the old $\Delta(v_0)$, so it is nonpositive.

Join consecutive marks whenever $\Delta$ is positive throughout
the open gap. There can be at most two failed joins. Indeed three
failures give three ordered nonpositive samples in open gaps.
Choose a positive sample on either side of these and in each of
the two intervening intervals. Each choice is possible because
there is a mark in the required open interval and every mark has
positive values arbitrarily nearby. For a positive $\varepsilon$
smaller than the four positive samples, $\Delta-\varepsilon$
has six distinct real zeros by the intermediate value theorem.
Its degree must be six, so its leading coefficient is negative.
After the last positive sample it must cross zero once more, a
contradiction. This also handles nonpositive samples at which
the discriminant only touches zero.

Thus the joined marks form at most three occupied intervals,
including singleton intervals. A mark joining to its neighbours
on both sides has positive discriminant.

## A common unit of length

On the smooth real locus use the differential $\omega$ defined on
a local representative $X$ and its tangent velocity $\dot X$ by
$$
 \det(X,\dot X,W)=\omega(\dot X)\,D F(X,W)
 \quad\text{for every }W.
$$
Here $D F(X,W)$ is the first derivative in direction $W$. Both
linear forms in $W$ vanish on the tangent plane. Both scale by the
square of any change of representative, including a variable
rescaling of $X$. This gives a smooth nonvanishing differential on
the real smooth locus.

To see translation invariance, first reflect through a fixed
smooth point $R$. Write the reflected point as $Y=aX+bR$. Where
the three points are distinct, $ab\ne0$ and
$$
 a\,D F(X,R)+b\,D F(R,X)=0.
$$
Consequently $D F(Y,R)=-a^2 D F(X,R)$, while
$\det(Y,\dot Y,R)=a^2\det(X,\dot X,R)$. Thus reflection reverses
the differential. Any translation by $g$ is the composition of
reflections through $R$ and $R-g$. At a given initial point $x$
one can choose $R$ so that both triples have distinct points.
The excluded values of $R$ are singletons and fibres of doubling,
hence finite. The real smooth group is infinite. The two secant
formulas are regular locally for this choice, proving preservation
of $\omega$ at $x$.

For local coordinates fix a smooth point represented by $B$,
a tangent direction $U$ and a transverse direction $W$. Write
$d(X)=\det(X,U,W)$, $c=d(B)\,D F(B,W)$ and use the coordinate
$$
  L(X)=c\,\det(B,X,W)/d(X).
$$
It is injective near $B$. Indeed, for two nearby representatives
$X,Y$ with the same coordinate, put $b=\det(X,U,Y)$. Then
$d(X)Y=d(Y)X+bW$. Substituting in the cubic and factoring out $b$
leaves a coefficient tending to $d(B)^2 D F(B,W)\ne0$, so $b=0$.
The derivative of $L$ along a path is its intrinsic velocity times
$$
  A(X)=c\,d(B)\,D F(X,W)/d(X)^2,
$$
which is positive near $B$. If two unit speed paths start
together, their local coordinates increase strictly. Composing
one with the inverse of the other gives derivative one on the
common range because the velocities agree at equal positions.
This gives local uniqueness, including a starting endpoint with
only one-sided continuity.

The nonempty grid $H$ is a coset. Translation by the difference of
any two sites preserves $H$. Each simple oriented arc with endpoints
in $H$ and no other site in its interior has the same absolute
$\omega$-length, say $\delta$. Indeed orient two such arcs
positively and translate their initial sites to agree. The two arcs
parametrized by positive length agree near the start. They agree up
to the shorter length by local uniqueness and continuity. If one
continued farther it would have an interior site. This comparison
also works for arcs initially on different components. Only the arcs
actually traversed between marks need to be compared.

## Velocities in a gap

On a positive interval write $s_1<s_2<s_3$ for the three depressed
roots. To construct them up to the limiting marks, put $R=\sqrt P$,
which is positive even at a marked double root. The function
$u\mapsto 3u-u^3$ increases strictly from $-2$ to $2$ on $[-1,1]$.
Apply its continuous inverse to $Q/R^3$ and multiply by $R$ to
obtain $s_2$. The other roots are
$(-s_2\pm\sqrt{12P-3s_2^2})/2$. These formulas are continuous
through a marked tangency. Subtracting two cubic equations and
dividing by the difference of their parameters gives
differentiability wherever the root is simple.
The three paths have disjoint interiors since
the direction is single-valued at every site. At a simple tangency
the two merging paths have opposite signs of $\omega$. The arc
lengths to the endpoint are finite. In fact, near a smooth endpoint
the factor $A$ above has a positive lower bound $m$. For any two
interior parameters sufficiently near it, Cauchy's mean value
theorem bounds the difference of a primitive of the intrinsic
velocity by the absolute difference of the $L$ coordinates divided
by $m$. Continuity of $L$ gives a Cauchy limit of the primitive.

Along the branch $X_i=U+vV+x_i(v)E$ the numerator
$\det(X_i,\dot X_i,E)$ is $\det(U,V,E)$. Differentiating in $x$
gives $D F(X_i,E)=(s_i-s_j)(s_i-s_k)/(9A)$ where the indices are
distinct. The three velocities in the differential coordinate are
$$
  u_i=\frac{9A\det(U,V,E)}{(s_i-s_j)(s_i-s_k)}.
$$
They sum to zero. The two outer velocities have the same sign and
the middle velocity has the opposite sign. The outer paths stay
distinct even at marked tangencies.

In a gap between consecutive marks the absolute increments of the
two outer paths are $a\delta,b\delta$ for positive integers $a,b$.
The middle path travels $(a+b)\delta$. Take primitives of the two
outer velocities, continuous at both ends. Cauchy's mean value
theorem gives an interior direction with
$$
 \frac ab=\frac{u_1}{u_3}=\frac{s_3-s_2}{s_2-s_1}.
$$
There is no need for finite derivatives at the marked endpoints.

## Six readings per positive split

At such a direction the three roots, whose sum is zero, are
proportional to $(-(a+2b),b-a,2a+b)$. Substitution gives
$$
 Q^2=k(a,b)P^3,\qquad
 k(a,b)=
 \frac{(a-b)^2(a+2b)^2(2a+b)^2}{(a^2+ab+b^2)^3}.
$$
For this $k$ take $d=(a^2+ab+b^2)/((a+2b)(2a+b))$ in the
no-root argument above. Thus the equation is a nonzero polynomial
condition of degree at most six. Its solutions include both orders
of $(a,b)$. When $a=b$, it reduces to $Q=0$, giving at most three
directions.

The open gaps are pairwise disjoint, so the chosen directions are
distinct. Read each gap in both orders. A fixed positive ordered
split receives at most six readings, including the two readings at
each of at most three directions in the equal case. Therefore at
most $3(j-1)$ gaps have cost $j=a+b$.

## The site budget

For $r\le3$ occupied intervals the number of gaps is $T-r$. In a
gap of cost $j=a+b$ the three open paths contain $a-1$, $b-1$ and
$j-1$ sites respectively. These site sets are pairwise disjoint,
including across different gaps. Each marked direction contributes
at least one site plus one for each adjacent gap, because a mark
with two neighbours has three distinct roots. Thus the occupied
sites number at least
$$
  2\sum j-3(T-r)+T+2(T-r)=2\sum j+r.
$$

Raising all costs below $t$ to $t$ adds at most
$3\sum_{j=2}^{t-1}(j-1)(t-j)=t(t-1)(t-2)/2$. Combining gives
$$
 2tT\le h+(2t-1)r+t(t-1)(t-2)\le h+6t-3+t(t-1)(t-2).
$$

## Lean status

The real finite-grid inequality is
`Orchard.ProjectiveCubic.GridClosed.pencil_bound` in
[PencilBound](../../Orchard/PencilBound.lean). The same module
contains `pencil_five` and the rounded sum over exterior points.
[PencilProjection](../../Orchard/PencilProjection.lean) supplies
the full list of costs to the angular proof. Its
`Orchard.angular_cubic_upper` uses the smooth-point lower threshold
`OrchardFibre.start` for $75\le n\le89$ and the full-degree and
no-line hypotheses on the real cubic.

The proof has four main parts.

* [PencilAxes](../../Orchard/PencilAxes.lean),
  [PencilMiddle](../../Orchard/PencilMiddle.lean) and
  [PencilContinuity](../../Orchard/PencilContinuity.lean) construct
  the real pencil and its ordered roots.
  [PencilCut](../../Orchard/PencilCut.lean) chooses a chart and
  [PencilChains](../../Orchard/PencilChains.lean) proves the
  three-interval bound by horizontal crossings.
* [PencilTranslation](../../Orchard/PencilTranslation.lean) proves
  translation invariance of the differential.
  [PencilUnit](../../Orchard/PencilUnit.lean) proves local and global
  uniqueness and [PencilSiteCount](../../Orchard/PencilSiteCount.lean)
  gives a common spacing.
  [PencilPrimitive](../../Orchard/PencilPrimitive.lean) constructs
  primitives continuous up to the limiting sites.
* [PencilConnection](../../Orchard/PencilConnection.lean) applies
  these results to joined marks.
  [PencilMeans](../../Orchard/PencilMeans.lean) and
  [PencilRatio](../../Orchard/PencilRatio.lean) give the Cauchy
  witness and the sextic and cubic root counts.
* [PencilPacking](../../Orchard/PencilPacking.lean) counts the
  marked and interior sites.
  [PencilChartTotal](../../Orchard/PencilChartTotal.lean) combines
  the budget with the split counts and
  [PencilDirection](../../Orchard/PencilDirection.lean) covers the
  affine chords, including chords through a site at infinity.
