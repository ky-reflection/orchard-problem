# Four steps force an ordinary line

Use the [boundary count](ends.md) for actual strips, and the [step and
coset labels](labels.md) at a triple with at least one deep integral
pivot, recognised on one cubic. A deep pivot contributes two ordered
directions. We prove a global deduction from the directions which need
to be priced by the class bounds.

## A local lemma

Suppose two pivots $p,q$ are deep at the same triple $p,q,r$, on the
same integral cubic, and $q=p+4h$ with their common signed step $h$.
Here the sign may be changed to arrange the equation. Then the line
joining $Z=p+2h$ and $r$ is ordinary. **Different such triples, counting
the pair of deep pivots as part of the data, give different ordinary
lines** in the applications below.

Use dual notation, writing supports by their primal points. Put
$p_i=p+ih$, $q_j=q+jh$, $r_k=r+kh$, and label the local triple at
$(i,j)$ by $p_i,q_j,r_{-i-j}$. Only the vertices explicitly derived
below are asserted to exist. The three supports through the central
vertex $C=(0,0)$ are $p,q,r$. On $q$ take the successive vertices
$A=(1,0)$ and $A'=(2,0)$, and on $p$ take $B=(0,-1)$ and
$B'=(0,-2)$. The signs are specified by the actual step on each
strip. The two neighbours $A,B$ are G because the pivots are deep.
Their common neighbouring vertex across the two triangles $CAW,CBW$
is $W=(1,-1)$ on $r$. This is the [good hexagon](../../docs/descent/crossing-968.md#crossing-lemma)
at $C$. In particular $W$ is the neighbour of $C$ in the direction
that closes the distance between $p$ and $q$. Equivalently $W$ is on
the first rows $p_1,q_{-1}$, with $A$ on the first row $p_1$ and
$B$ on $q_{-1}$. These choices follow from the shifted triples and
their unique signs at $C$.

On $q$ the triangle on $AA'$ on this side has apex
$U=(2,-1)$, on $q_{-1}$. On $p$ the corresponding triangle on $BB'$
has apex $V=(1,-2)$, on $p_1$. Because $A$ and $B$ are G, $AUW$
and $BVW$ are also triangles. In particular $WU,WV$ are edges.
Since $p_2=q_{-2}=Z$, $U$ and $V$ are both on $Z$. They are distinct
since $W$ is regular and these are different rays on different lines.
Neither is on $r$. The coordinate check is as follows.

| vertex | first support | second support | third support |
|---|---|---|---|
| $C$ | $p$ | $q$ | $r$ |
| $A$ | $p_1$ | $q$ | $r_{-1}$ |
| $B$ | $p$ | $q_{-1}$ | $r_1$ |
| $W$ | $p_1$ | $q_{-1}$ | $r$ |
| $A'$ | $Z$ | $q$ | $r_{-2}$ |
| $B'$ | $p$ | $Z$ | $r_2$ |
| $U$ | $Z$ | $q_{-1}$ | $r_{-1}$ |
| $V$ | $p_1$ | $Z$ | $r_1$ |

Take an arrangement line missing these eight regular vertices as
the line at infinity. There is one since $n>24$. All the specified
edges become ordinary bounded segments. At $W$ the cyclic order is
$U,A,C,B,V$ followed by the ray opposite $C$. Thus in this chart
that last ray enters the triangle $WUV$ and meets its base at
$O=Z\cap r$. No other support passes through $O$. It would have to
exit the triangle through the interior of $WU$ or $WV$, or through
$W$ along $r$. Likewise there is no other vertex in the open base
$UV$ or the open segment $WO$. A line through a different interior
point of the base would have to meet one of the same edges or $W$,
and the three lines at $W$ are known. This proves ordinariness and
the two triangular sectors at $O$ incident to $OW$.

## Why the charge is injective

A fixed $O$ has four rays. The choice of the neighbour $W$ determines
$C$ as the next vertex past $W$. At $C$ it also determines the two
deep pivots as the two other supports. The occurrences at deep
vertices are unique, and each recognised triple is used only once.
For the models below an event is counted only when the third pivot
is not deep, so there is only one such pair at $C$.

Two opposite choices of $W$ would force all sectors at $O$ triangular,
with all neighbours regular. Each choice gives exterior triangles on
both sides of its vertex in the quadrilateral of the four neighbours
of $O$, namely the triangles with apices $A,B$. This contradicts the
[opposite-side obstruction](../../docs/descent/one-sided-strips.md#summing-over-the-exceptional-centers).

For adjacent choices suppose the second neighbour is $U$. The next
vertex beyond $U$ on $Z$ is $A'$ by the triangle on $AA'$ and the
order along $Z$. Hence the second event has its centre at $A'$ and
has $q$ as one of its deep pivots. On $q$ the two centres $C,A'$
are just two steps apart with $A$ between them. The two strips share
an interior vertex $A$ and consequently are the same strip. Thus
the two events use the **same** cubic. At the first event the group
equation is $2Z+r=\kappa$, since $p+q+r=\kappa$. At the second the
two supports at $O$ are interchanged, so $2r+Z=\kappa$. This would
give $Z=r$, impossible. The case of $V$ interchanges $p$ and $q$.

## Circular classes

In the circular model of the [label proof](labels.md#1-the-circular-class)
use $(x,y,z)$ for the three consecutive distances. If $x=4$, the third
pivot cannot be deep, since its partners would collide or swap in two
steps. If both $p,q$ on the ends of that distance are deep,
$q-2h$ and $p+2h$ are occupied, as are their intermediate positions.
They have the same circular index. This remains true for concatenated
incomplete runs, since we follow two genuine unit steps from each
side. Thus $q=p+4h$ and the local lemma applies. The same argument
works in the literal sum model.

Remove two directed units at each event used. Call the new totals
$\widetilde M_C$. The permitted row cost when any arc is four is
now at most two. If two arcs are four it was already at most two.
Keep the old bound of six when all exceed four. In the literal sum
model take the minimum with its previous row cost.

## Two complete cosets

For a class $P,Q,Q$ with both cosets complete of order $N$, apply
the lemma to the two $Q$ pivots at cyclic distance four when both
are deep. The $P$ pivot cannot be deep in that case. Again the
remaining contribution of the row is at most two. The charges in
this model and in the circular model use disjoint events. We have
proved, with $t_2$ ordinary lines,
$$\sum_C(M_C-\widetilde M_C)\le2t_2.$$

Write $s$ for the number of distinct $Q$ users, $w$ for the number
of them with repeat occurrences, $u,v$ for the sizes of the two
colour classes of the singles given by the [exterior point](../../docs/descent/oval-review.md).
Thus $u+v=s-w$. For $k=3,4$ let $Z_k$ bound the **ordered** pairs
of users in recognised rows with $Q$ distance greater than $k$.

On a cycle of length $N\ge12$ a set of size $i$ has at least
$$b_k(i)=d(2k+1-d),\qquad d=\min(i,N-i,k)$$
outgoing pairs of cyclic distance at most $k$ to its complement.
Indeed an interval maximises internal close pairs. To see this,
among maximisers minimise total cyclic distance to zero. If some
member is farther than an absent point, reflect the cycle exchanging
them and move each singly occupied reflected pair to the half
containing zero. The axis has its ends at the two midpoints of the
arcs between the chosen positions. Points in the same half are at
most as far apart as after reflecting one to the other half, by
the two arc lengths. Thus the change does not reduce close pairs
between two singly occupied pairs. Full and fixed pairs cause no
change. The sum of distances to zero decreases strictly, a contradiction.
The resulting set is an interval, including either choice at a tie.
Its outgoing count is $2\sum_{j=1}^k\min(j,i,N-i)$.

Start with $s^2-u^2-v^2$ pairs. Remove $2k+1$ from each repeated
source and at least $b_k(u),b_k(v)$ from the two single groups, initially
including targets outside the users in these removals. At most
$(N-s)\min(s,2k)$ must be restored. A second bound removes the repeated
loops and at least $(2k-N+s)_+$ other targets per repeated source.
From single sources into repeated targets at least
$(b_k(w)-w(N-s))_+$ additional deletions apply by symmetry. Therefore
we can take the smaller of
$$\begin{aligned}
&\max_{u+v=s-w}
  (s^2-u^2-v^2-(2k+1)w-b_k(u)-b_k(v))+(N-s)\min(s,2k),\\
&s^2-\lceil(s-w)^2/2\rceil-w-w(2k-N+s)_+-(b_k(w)-w(N-s))_+.
\end{aligned}$$
For $r$ distinct $P$ users, intersect each bound with the reflection
bound $A$ at $k=4$ or $B$ at $k=3$ from [the old model](labels.md#5-two-complete-cosets).
The total modified contribution is at most
$$2\min(A,Z_4)+\min(B,Z_3),\qquad m\ge r+s+w.$$
Indeed each unordered pair at distance at least five can have six
units, and at distance four only two. The ordered-pair convention
accounts for the factors.

## Two separate incomplete runs

Here a complete coset of order $N$ occurs with two incomplete runs
of lengths $x\le y$, both at least six. The bound for the size of
the occupied set can be raised from $x+2y$ to $x+2y+4$.
If both runs are in one orbit, $N\ge x+y$ suffices. Otherwise take
an occurrence with pivot in the longer run. Its partners are in the
complete orbit and in the other run. By the
[projection proof](labels.md#why-three-distinct-cosets-cannot-have-two-complete-ones-here)
with one complete partner orbit the pivot is on the oval and the
step preserves components. Applying this also to the shorter run,
both runs are on the oval. On the oval the full orbit of that shorter
run projects to occupied directions via the complete partner orbit.
The step in the run must therefore be a single mesh step since the
projection is a homeomorphism. Between consecutive positions of
this grid there is exactly one position of the longer run's orbit,
a distinct translate. At least five of these intervening positions
must be absent from the actual arrangement or equal to the pivot
itself, since six central directions are consecutive. Hence $N\ge y+4$.

## Scope

The new [size calculation](check_four.py) retains the other models
unchanged. It uses the [same combination proof](profiles.md) on
$\widetilde M$, which is even, no larger than the old count, and
removes charges only within the event's own class. The injective
ordinary-line charge concerns the whole configuration. It is used
once before applying the bounds to individual curves.
