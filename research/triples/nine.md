# Nine common originals on two complete cyclic grids

Work in the branch in which **no line has four original points**.
Call an integral strip cubic selected if its entire smooth original
set is a complete cyclic coset of order $55,56,57,58$ or $59$ closed
under collinear completion. Only the smooth originals enter the following
statement.

**Lemma.** Two distinct selected cubics have at most eight common
members, except possibly at orders 55 and 55. In the exception all
nine lie on both of the canonical order-11 cosets described below.
Consequently, if on each selected cubic of order 55 the eleven members
of that coset are given weight $47/50$ and all other members weight one,
the inner product of any two distinct selected incidence vectors is
at most eight.

## The sum at a complete intersection

Assume there are nine common members $I$. By Bézout they constitute
the entire intersection with multiplicity one. On one of our cubics
write the group sum of a line section on the smooth locus as $\kappa$.
We have $\sum_{x\in I}x=3\kappa$.

For completeness, use the smooth-locus group law including tangent
multiplicity. Two pairs with the same sum give linearly equivalent
degree-two divisors by adjoining the common residual point and taking
the quotient of the two lines. Thus a divisor consisting of nine smooth
points is equivalent to eight copies of any fixed smooth base point
plus the point prescribed by its sum. The cubic section giving $I$ and
three generic line sections are linearly equivalent by the quotient
of their forms, working over the complex numbers. Equivalent divisors
consisting of one smooth point must agree. Indeed a rational function
with just one simple pole at a smooth point and regular everywhere
else would become a section of the hyperplane bundle on multiplication
by a generic line through the pole. Every such section is linear, by
the plane cubic restriction sequence
$0\to\mathcal O_{\mathbf P^2}(-2)\to\mathcal O_{\mathbf P^2}(1)
\to\mathcal O_C(1)\to0$ and $H^1(\mathbf P^2,\mathcal O(-2))=0$.
It would vanish at the other two intersections and hence give the
original line up to scale. This argument also works for an integral
singular cubic since only smooth points are used as divisors.

Label a closed cyclic coset by $\mathbb Z/N$ in step coordinates, and
write $\sigma$ for the sum of a collinear triple. The sum just proved
becomes $\sum_{x\in I}x=3\sigma\bmod N$ in those coordinates.

## A representation bound used on the fibres

For sets $A,B$ of sizes $a\ge b$ in a cyclic group of prime order $p$
let $r(s)$ count ordered representations of $s$ as $x+y$ with
$x\in A,y\in B$. For integral $0\le t\le b$ the truncated sum satisfies
$$\sum_s\min(t,r(s))\ge t\min(p,a+b-t). \tag{1}$$
Here is a proof of Pollard's inequality for this use. Induct on $b$,
starting with $t=0$, $b=1$ or $a=p$. Translate $B$ to give
$0<j=|A\cap B|<b$. Otherwise every translate meeting $A$ is contained
in it, so a nonzero difference from $B$ preserves $A$, forcing $a=p$.
Put $U=A\cup B$, $V=A\cap B$. The representation function is the sum
of those for $(U,V)$ and $(A\setminus B,B\setminus A)$, by expansion
and commutativity. When $j\ge t$ the first part alone suffices by
induction. For $j<t$ its values are at most $j$. Use its full mass
$j(a+b-j)$ and the inductive bound at $t-j$ on the second part.
Here $a+b-j\le p$, and the resulting sum is $t(a+b-t)$. This proves (1).

For three sets of sizes $x\le y\le z$ in that group, the number of
ordered triples with prescribed sum is at most
$$U_p(x,y,z)=\min_{0\le t\le x}
 \{xy-t(\min(p,x+y-t)-z)\}.$$
Indeed at most $tz$ of the truncated mass can be at the target sums.
For a cyclic kernel of order eight use the corresponding bound obtained
by splitting all three sets into two parity fibres, using the four
compatible ordered parity triples and taking the maximum over the
sizes of the two parts of each set. Repeat at order four, ending at
order two. A translation of the third set permits the parity target
zero. Different targets within each fibre are covered by the same
upper bound.

## The nine-member calculation

Let $T$ count ordered triples from $I$ of prescribed sum, with
repetitions allowed. Split $N=dh$ as follows, using the quotient of
order $d$ and kernel of order $h$. With $w_i$ the nine membership
counts in the quotient and $z=\sigma\bmod d$, use
$$
 \sum_i w_i=9,\qquad \sum_i i w_i=3z\bmod d,\qquad
 T\le\sum_{i,j\bmod d} U_h(w_i,w_j,w_{z-i-j}).
$$
The [finite check](check_nine.py) uses only bounded integer counts.
It gives the following bounds, including the necessary conditions in
the last column.

| $N$ | $d$ | $h$ | bound on $T$ | required for $T>61$ |
|---:|---:|---:|---:|---|
|55|5|11|67|all nine in a single fibre $i$ with $3i=z$|
|56|7|8|61|impossible|
|57|3|19|63|three in each fibre|
|58|2|29|61|impossible|
|59|1|59|61|impossible|

For 55 the fibre is unique. In the full grid there is a unique solution
to $3e=\sigma$, and the canonical order-11 coset is the translate by
$e$ of the subgroup of order 11. It depends only on the original grid
and its completion law. When $I$ is in this fibre translate its origin
to $e$. The two holes in $\mathbb Z/11$ must be $b,-b$ with $b\ne0$
by the sum identity. Of the nine remaining elements, zero is fixed
by $x\mapsto -2x$, and exactly two more have image outside $I$.
They are the two preimages of the holes, both retained since
$2b\ne\pm b$. There are six distinct tangency pairs with both ends
retained. Moreover $T=67$ by subtracting from $11^2$ the triple
positions meeting a hole, by inclusion and exclusion. No triple
of holes has sum zero. Thus there are eight distinct unordered
three-point lines in $I$.

## Comparing the two laws

Write $t$ for the common number of three-point lines in $I$,
$d_C$ for the number of distinct pairs $x,y$ in $I$ satisfying
$2x+y=\sigma$ on the first cubic, and $f_C$ for $3x=\sigma$ there.
Then $T_C=6t+3d_C+f_C$ and $d_C+f_C\le9$. Define $d_D,f_D$ likewise.
Every pair outside the $3t$ pairs of those triples must be a tangency
pair for at least one of the two cubics. Otherwise both complete it
by a third original point, which must be the same by the no-four
assumption, hence in the intersection. In particular
$$3t+d_C+d_D\ge36,\qquad t\ge6.$$
Choose the side with larger $d_C$. It has $T_C\ge63$, by
$6t+3\lceil(36-3t)/2\rceil$ for $6\le t\le12$. The value at $t\ge7$
is at least 66.

The only possibility at order 57 is therefore $t=6$, $d_C=9$. Then
$I$ is invariant under the permutation $x\mapsto\sigma-2x$.
Modulo 19 this permutation has one fixed point and all other orbits
of length nine, since $-2$ has order nine modulo 19. At most three
members of $I$ could project to the fixed point, so the projection
must have nine distinct values. But $U_{19}(9,9,9)=61$, impossible.

The larger side is consequently the special fibre at 55. There $t=8$
and $d_C=6$. Thus $d_D\ge6$ and $T_D\ge66$, forcing the same conclusion
on the second side. This proves the lemma since $9(47/50)^2<8$.
