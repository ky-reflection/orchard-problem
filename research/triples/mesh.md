# A loss for strips on a nearly complete grid

Use an integral cubic with $a\ge42$ smooth originals forming a set $A$.
Use [the chains](chains.md) on it, choosing any subset of classes. In
one system let $j$ be its chain count and $M'$ the number of recognised
directions after paying for exceptions. Whenever $M'>0$ we claim
$$M'+4j\le a^2-3a+6-Q(a),$$
where
$$Q(a)=\min_{0\le r\le8}
 \left\{r(a-r-12)+[4a-30-36r-2r(r-1)]_+\right\}.$$
The minimum is over integers. For example $Q(44)=112$, $Q(56)=186$,
and $Q(a)=4a-30$ from $a=58$ onwards. This uses no hypothesis about
the number of original points on lines of multiplicity four or more.

## Either the diagonal is small or most points form one grid

Write $T$ for the distinct triples on $A$ alone, ignoring any exterior
points. The [end count](chains.md#four-directions-per-chain) gives
$M'+4j\le 6T$. If $6T\le a^2-7a+36$ we are done by using $r=0$ in
the minimum. Otherwise the ordered failure count in the smooth group
is $D<7a-36$, since $a^2-6T$ includes the failures.
By the [two rectangles](uniform.md#a-direct-injection),
$l(a-l)\le D$ for every translation loss $l$. Therefore $l\le7$
or $l\ge a-7$ since $8(a-8)>7a-36$. The translations with $l\le7$
form a finite subgroup $H$ by subadditivity, symmetry and $14<a-7$.

Take $x$ with $d_x\le6$. Each of the $s$ points outside $x+H$ costs
at least $a-13$ failures by the arrow inequality. Thus $s\le8$.
The coset must be closed under completion as otherwise
$(a-s)(a-2s)>7a-36$ failures would be forced. Both orders of the
cross pairs give $2s(a-2s)\le D$, so $s\le3$ by concavity on $[4,8]$.
Write $B=A\cap(x+H)$, $u=a-s\ge39$ and $r=|H|-u$. The mean
loss on $B$ under the translations of $H$ gives $ur\le7(u+r)$.
In particular $r\le8$.

Every original path on this cubic used for a chain has at least
six columns. Its twelve or more central partners are distinct and in
$A$. Among the two lists of partners one has consecutive members of $B$,
so the step $h$ is in $H$. Each list meets $B$, hence both are entirely
in $B$. The pivot too is in $B$ by closure. This holds for every
original path separately, independent of whether they are joined.

## The order of a projection

The identity component is a circle. Indeed $H$ has order at least 39
and the component group has size at most two. The coset meets either
one or two components in equally spaced grids of the same order
$N\ge20$ on each. Choose one of the two signed steps $\epsilon$ of that
grid in the identity component. For $p\in B$ let
$J_p(q)=\kappa-p-q$. This involution preserves the full coset.

Call the pivot bad if a two-element orbit in the coset contains no
member of $B$ other than possibly $p$. This requires two holes or the
pivot paired with a hole. Two distinct holes determine the pivot, and
a given hole allows at most four solutions of $2p=\kappa-\text{hole}$.
There are at most $\binom r2+4r$ bad pivots. At any other pivot all
two-element orbits give occupied pencil directions. A central column
always uses a two-element orbit. Fixed points of the involution cannot
give central columns. We prove that at every good pivot a retained
path has step $\{\epsilon,-\epsilon\}$.

Use [projection from the pivot](../../docs/descent/oval-review.md#projection-and-the-two-grids).
The partner lists have increments $h,-h$. First suppose $J_p$ preserves
the components. The images of the different components are disjoint
intervals in the pencil, so a list of six consecutive vertices cannot
alternate between them. Thus $h$ preserves components. On the partner
component choose coordinates modulo $N$ with $J_p(t)=-t$.
The grid is invariant under reflection and has mesh one. Its
two-element orbits are represented on $(0,N/2)$ by successive
integers or successive half-integers. Their projected directions
have this order or its reverse. Only the two ends of the interval
can have a fixed orbit.

Six consecutive columns follow consecutive entries of this list
cyclically, possibly crossing the gap between its ends once. In an
unbroken piece the first partner has coordinate $\pm d_i$, where
the successive $d_i$ differ by one with fixed orientation. Two
adjacent equal signs give $h=\pm\epsilon$. Otherwise the signs
alternate. The arithmetic progression on any three successive
terms of a piece gives $4d_{\rm middle}=0\bmod N$, hence
$d_{\rm middle}=N/4$. This excludes four terms in one piece.
In the only remaining split $3+3$, the middle of the first three
is within two units of an end of the folded interval, impossible at
$N\ge20$. This also treats a missing fixed orbit at a flex.

If $J_p$ exchanges the components, projection on either is a
homeomorphism to the pencil. The full coset meets both components.
The representatives on the first component follow the grid consecutively.
If $h$ exchanges components they alternate between the two partner
lists. Two successive displacements of stride two would be $2h,-2h$
but must be equal, impossible as the six partners on the first list
are distinct. Thus $h$ preserves components. A single list on the
first component now shows $h=\pm\epsilon$.

## Columns unavailable even at ends

At a good pivot every path has both first rows $p\pm\epsilon$.
A first-row point cannot be a central partner even in an end column.
For each end or interior column, the triangle over any incident path
edge has that first-row support through the apex as the third support.
It is distinct from the triangle sides and misses both ends of the
edge. The corresponding assertion on the other side gives the second
first row.

For either sign $\sigma=\pm\epsilon$ consider
$$ (p,\ p+\sigma,\ \kappa-2p-\sigma),\qquad p\in B.$$
Omit bad pivots. There are at most six further degeneracies per sign,
since $3p$ must equal $\kappa-\sigma$ or $\kappa-2\sigma$. At most $r$
choices lose the second point and at most $4r$ lose the third to a
hole. Each valid choice excludes both ordered directions at $p$ on
a triple of $B$, for the first row would have to be a partner there.
For the two signs to give the same pair of partners requires
$3p=\kappa$, true at most three times. Thus at least
$$
 \max\{0,4(u-\tbinom r2-4r-6-5r)-6\}
   =[4u-30-36r-2r(r-1)]_+
$$
directions counted in $6T(B)$ cannot be used even at chain ends.

The [coset deletion estimate](cubic.md#full-cosets) gives
$6T(B)\le u^2-3u+6-r(u-r-12)$. Subtract the unavailable directions.
The resulting upper bound increases with $u$ for $u\ge39$, $r\le8$,
since increasing $u$ by one costs at most four in the positive part
and gains $2u-2-r$ elsewhere. Replace $u$ by $a$ and take the largest
of the nine upper bounds. This proves the claim.

[The profile calculation](check_mesh_profiles.py) changes only the
per-curve diagonal and its capacity in the chain calculation.
The class estimates remain valid for the same chains and labels.
