# A real obstruction to dense complete PQQ classes

Research note. Use the [strip and step conventions](merging-research.md#steps-and-labels). Consider two complete distinct orbits $P,Q$ of order $N$ with label $P,Q,Q$ on an integral cubic $C$. Assume at least one original point lies off $C$, as in the application of the [component cap](shift-593.md). Write $m$ for occurrences and $M$ for the mutually recognised deep directions of this class. The strips here are actual runs of consecutive vertices on the supporting line. The conclusion uses this order hypothesis.

**Claim.** The $Q$ occurrences admit two colours, opposite on every mutually recognised pair. For $N\ge28$ one has
$$\boxed{M\le (5N/4-8)m.}$$
In particular the old price $3N/2-23/2$ drops by $N/4-7/2$ per occurrence. At order 52 the price falls from $66.5$ to $57$. This excludes the earlier extremal density on even one cubic, independently of the number of other cubics.

## Locating the two orbits

Suppose there is a strip at $q\in Q$, since otherwise $M=0$. For a fixed $q$ projection onto its pencil identifies residual points by the involution $R_q(z)=\lambda-q-z$, where $\lambda$ is the line sum in the group law. Use the tangent for projection of $q$ itself. The map is continuous on the smooth locus. Its only identifications are precisely those of this involution, by intersection degree three. Every $Q$ position gives an actual direction occupied by original points, including $q$ itself since $R_q(q)\in P$. These $N$ directions are distinct, since $R_q$ interchanges $P$ and $Q$. On our strip their $Q$ indices in step coordinates form a run with constant increment $1$ or $-1$. They must also occur consecutively in the cyclic pencil order of these $N$ directions, with one orientation throughout.

Recall briefly the real topology used here. A smooth real plane cubic has a pseudoline and possibly one oval. Indeed the components are disjoint circles in the projective plane, precisely one noncontractible by odd degree and mod-two intersection, and a line meeting the interiors of two disjoint or nested ovals would have at least four intersections. The oval bounds a disk, and every line through its interior crosses its boundary twice. A tangent to the oval has no other oval point by degree, since every line also meets the pseudoline. The identity component of the smooth real group is a circle in the compact case, with cosets parametrised by translation. This follows also from the exponential map of a connected one-dimensional real Lie group. In the singular case normalization gives a projective line with either zero, one or two real points removed above the singularity. In the noncompact cases the identity component is a line and the component group has order at most two, precluding $N\ge9$. In the remaining case there is just one circle. These facts suffice without specifying a flex as group origin.

If $h$ stays in the identity component and $P,Q$ lie on the same circle, then $R_q$ acts on it by reflection. Its quotient is a closed interval embedded in the pencil by the preceding projection property. In a circle coordinate of period one the $Q$ positions are equally spaced, in general with the generator $h$ a different primitive step. Fold at the two fixed points of $R_q$. The two halves of the $Q$ grid alternate strictly along the folded interval. In fact, measuring distance in units of $1/N$ from one fixed point, the two sequences are
$$\alpha+j,\quad 1-\alpha+j,\qquad j=0,1,\ldots,$$
truncated at $N/2$. Neither $0$ nor $1/2$ is possible for the fractional offset $\alpha$ since reflection takes $Q$ to a disjoint grid. On each half, positions two places apart in the folded list advance by one mesh unit, in opposite senses on the two halves. Thus four consecutive positions within the list cannot be an arithmetic progression in the circle.

For a run of six crossing the gap between the two ends of the list the only split avoiding four consecutive positions on one side is $3+3$. The two-step displacement within the first three is $\pm1$ in mesh units. But the two-step displacement from the penultimate position to the first position has circular distance at least $N/2-3>1$ for $N\ge9$ because these positions are within two and one mesh units of opposite fixed points. This excludes the split $3+3$. Hence the same-circle case cannot occur.

Suppose $h$ exchanges components. There are $N/2$ points of each orbit on each component. At a pseudoline pivot the two components are each preserved by $R_q$ because the other two points of a transverse real line are on the same component. Their two folded intervals in the pencil are disjoint by degree. Alternation of components for six successive partners is impossible. At an oval pivot, projection of the oval identifies it homeomorphically with the whole pencil. This follows from the two intersections with the oval on every nontangent line through $q$, counting the tangent by continuity. The oval representatives of the $N$ directions are the two disjoint equally spaced grids $P$ and $Q$ on the oval, of size $N/2$ each, alternating cyclically. In successive pairs of steps on the strip the oval representatives advance by $2h$ on one grid and $-2h$ on the other by reflection. The two grids in pencil order must instead advance by the same mesh unit in the same sense. This would give $4h=0$, impossible.

The remaining case therefore has $Q$ on the oval and $P$ on the pseudoline. The reverse assignment would pair a pseudoline partner with an oval partner at a pseudoline pivot, which was excluded above. Projection at $q$ also shows that $h$ is a mesh unit up to sign, although that conclusion is unnecessary for the colouring.

## One extra original point

Fix any original $x$ off $C$. Projection from $x$ pairs points of the oval by a continuous involution $T$, assigning tangencies to themselves. For a strip at $q$ the oval representatives $r$ of its successive partners avoid $q$ and $T(q)$. Indeed the line $qx$ cannot be a regular $PQQ$ triple, and $q$ itself is inadmissible. The representative arc traced between consecutive pencil vertices cannot cross $T(q)$, since $qx$ is an occupied direction, or $q$, since the tangent direction is occupied by $R_q(q)$. Thus the whole strip stays in one component of the oval cut at $q,T(q)$.

* If $x$ is outside the oval disk, lines from $x$ meeting the disk form a closed interval of the pencil. Indeed, choose an affine chart containing the disk and apply the two supporting tangents from an exterior point, allowing $x$ at infinity. Use the linear order on this interval. If $\pi(y)=xy$, the values $\pi(r)$ along the strip are all strictly greater than $\pi(q)$ or all strictly smaller. Colour by that sign. The opposite sign is necessary at a mutually recognising $r$.
* If $x$ is inside, $T$ is a fixed-point-free circle involution, hence orientation preserving. Fix an orientation and colour by $r\in(q,T(q))$ or $r\in(T(q),q)$. In the first case cyclic order is $q,r,T(q),T(r)$ by applying $T$ to the first arc. Thus $q$ has the opposite sign at $r$. The second case follows by reversing orientation.

An affine chart as used in the exterior argument exists by taking a line sufficiently close to an oval tangent on its exterior side. The contact has order two by the pseudoline intersection, and compactness excludes any other oval intersections nearby. In this chart the disk is convex by the two-intersection property.

This two-colouring applies to occurrences, with no requirement that a repeated user keep one colour. Together with colour $P$ it gives the three-colour estimate of the [merging argument](merging-research.md#three-colours) at every order.

## Deep directions

Let $r,s$ be distinct users of $P,Q$ respectively. Let $w$ count $Q$ users with at least two occurrences, so $m\ge r+s+w$. The ordered $Q$ to $Q$ count is bounded by
$$s^2-(s-w)^2/2-w\le s^2/2+(s-1)w.$$
For $P$ to $Q$, a deep column requires the two $Q$ partners to have signed difference outside $[-4,4]$ in step coordinates. Otherwise within two columns they coincide or two successive columns exchange them. In particular this restriction holds even across repetitions. At an odd order it forbids nine partners per $P$, at even order eight or ten partners, with exactly half the $P$ positions of each type. Thus the count is at most
$$\min\{rs,(N-10)r+N\}.$$
For $Q$ to $P$ use $\min\{rs,rs-7s+8(N-r)\}$ as in the [order estimate](shift-593.md#two-complete-cycles). Each $q$ excludes the same seven offsets $[-3,3]$ across repetitions, and a missing $P$ position is among the exclusions for at most eight $q$.

Put $k=5N/4-8$. Since $s-1\le k$ at $N\ge28$, absorb $(s-1)w$ and work with $r+s$. If $s\le N/2$, then
$$2rs+s^2/2\le(2N/3+N/4)(r+s)\le k(r+s).$$
Otherwise the excess is at most
$$9N+(N-18+s-k)r+s^2/2-(k+7)s.$$
At $r=0$ this is at most $9N-(3N/4-1)N/2\le0$. At $r=N$ it is increasing in $s\in[N/2,N]$, and vanishes at $s=N$. This proves the claim by linearity in $r$. For $25\le N\le27$ one can retain the previous price $3N/2-23/2$. At all orders one can also use the basic three-colour bound.

## Whole triples and simultaneous classes

Let $T_*$ denote the sixfold count of [recognised whole triples with at least two deep occurrences](whole-triples.md), restricted to this class. Put $u=s-w$. At least one $Q$ occurrence is deep, so the offset avoids $[-3,3]$. At a fixed $P$ there are at most $N-6$ choices for a pointed $Q$ partner, counting both ends of the pair, by the same reflection test. Thus
$$T_*\le3\min\{r(N-6),\,s(N-7),\,s^2-u^2/2\}.$$
Writing $c=2-\sqrt2$, one has $s^2-u^2/2\le cs(2s-u)$ by completing the square. Adding the corresponding lower bounds on $r$ and $2s-u$ gives
$$\boxed{T_*\le \frac{3cN(N-6)}{N-6+cN}\,m.}$$
For odd $N$ replace $N-6$ by $N-7$. These counts use different shallow allowances in the global inequalities.

For a family of these complete classes with $N\ge28$, let $m_{C,N}$ count their occurrences, adding over all labels of this type on $C$. If each cubic has at least one exterior original, their combined deep count satisfies
$$\sum M\le\sum_{C,N}(5N/4-8)m_{C,N}
\le \sum_{C,N}(5a_C/8-8)m_{C,N}.$$
The auxiliary point can be chosen separately on each cubic. No pairwise intersection improvement on Bézout is needed. In the [shifted moment](shift-593.md#the-shifted-moment-and-its-diagonal), each such occurrence saves at least
$$\frac{a_C/24+31/6}{a_C-17/4}$$
from its weight allowance $2/3$ whenever $61\le a_C\le105$. This bounds their frequency in any near-equality case for the total weight. It does not limit the raw number of different cubics carrying sparse classes, nor by itself improve the unconditional numerical threshold.
