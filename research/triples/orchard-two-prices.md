# Two local prices for the orchard bound from 75

For a set of $n$ distinct real projective points, let $t_r$ count
lines with exactly $r$ of the points. Call the points originals and
the lines counted by $t_3$ exact triples.

**Conditional upper bound.** Under the arrangement, cubic and local
charge inputs specified below, for every $n\ge75$,
$$
 t_3\le \left\lfloor n(n-3)/6\right\rfloor+1 .
$$

The same two local inequalities and the same weighted incidence
inequality work throughout. Below 114, give points on a largest
cubic weight one and the other points weight three. Every price
restricts the size of the *same* second largest cubic. From 114 on,
give the largest cubic weight zero and choose a price that cancels
the square root in the incidence bound. Only two endpoints remain.

This is an alternative proof of the numerical implication. Its
finite part has a [standalone integer and rational check](orchard_two_prices.py).
It does not change the Lean development. The [construction](cubic.md)
is separate. As in the [geometry audit](geometry-audit.md), the
passage from actual real arrangements to the inputs needs review.

### Reading the proof

1. The [cut estimate](#a-cut-and-a-small-complement-from-the-same-argument)
   and [two local charges](#two-prices-on-a-common-list) give the
   same constraints for every size. The [closed-star lemma](orchard-stars.md)
   bounds the total contribution of a cubic.
2. For [114 and above](#from-114-on-two-endpoints), use just the
   real-price conclusion of that lemma. The comparison is analytic
   on two sides of a balanced split. It has no cutoff at a large
   finite size.
3. For [75–113](#the-finite-range-75-through-113), use integer
   prices. Of 2161 pairs, 2130 need no further geometric refinements.
   The other 31 admit either the three short-range arguments here or
   the [existing inputs](#finite-range-alternatives) on the same pairs.

## An incidence inequality

Suppose $S_i$ are subsets of a finite set with $|S_i|=9+x_i>9$
and pairwise intersections of size at most nine. Assign nonnegative
weights to the points. Let $L>0$ be their sum of squares and $z_i$
their sum on $S_i$. Then
$$
 \boxed{\displaystyle\sum_i\frac{(z_i^2-9L)_+}{x_i}\le L.} \tag{1}
$$
Here $u_+=\max(u,0)$. Put $u_i=(z_i-3\sqrt L)_+/x_i$,
$Y=\sum x_i u_i^2$ and $R=\sum u_i$. The squared norm of
$\sum u_i\mathbf 1_{S_i}$ is at most $Y+9R^2$. Pair this vector
with the weights and use Cauchy to get
$$
 (Y+3\sqrt L\,R)^2\le L(Y+9R^2).
$$
Cancel the last terms. If $Y>0$, division by $Y$ gives
$Y+6\sqrt L\,R\le L$, exactly (1). If $Y=0$ all summands vanish.

Suppose a subfamily must contribute at least $D>0$, and a set of
size $9+x$ has contribution at most $c(x)$ and weight at least
$z(x)\ge0$. Some contributing size must satisfy
$$
 D\big(z(x)^2-9L\big)\le c(x)xL.                              \tag{2}
$$
Otherwise summing the strict reverse inequalities over contributing
sets contradicts (1).

## A cut and a small complement from the same argument

Assume a violation. A pair is defective if its line is not an exact
triple. Write
$$
 e=\binom n2-3t_3\le f=n-4-\delta,\qquad \delta=2[3\mid n].
$$
A four-point line accounts for all six pairs. Use the
[family](threshold-120.md#the-family-and-the-cut) of all geometrically
irreducible cubics containing at least twelve smooth originals.
Their smooth sets meet pairwise in at most nine points by Bézout,
so this family is finite. A singular original lies outside the
smooth set. For this section take **any** member and write $A$ for
its smooth set, $m=|A|$, $k=n-m$, and $P$ for the number of exact
triples of the original configuration wholly in $A$.

The inputs here are the [smooth group law and all-smooth bound](cubic.md)
and the [closed-grid projection estimate](pencil-grid.md#a-finite-closed-grid)
at step four. We claim
$$
 \boxed{m<4k+14,\qquad
 \eta=m-3k\ge12\ \Longrightarrow\ 24P\le3m^2+k^2-16-4\delta.}       \tag{3}
$$
Let $G,G'$ count ordered defective pairs inside and outside $A$,
and $Z$ the wholly exterior exact triples. Counting the three kinds
of pairs, as in the [cut identity](threshold-120.md#the-family-and-the-cut),
gives
$$
 W=n(n-1)+f-3mk-6P=3(G+G')/2+6Z+f-e\ge0.                         \tag{4}
$$
The second conclusion in (3) is $W\ge\eta(m-k)/4$.

**Two rectangles.** Count ordered failures $D$ of
$\kappa-x-y\in A$ for $x,y\in A$, including the diagonal. Here
$\kappa$ is the collinearity sum in the smooth group. For any
translation losing $u$ elements of $A$,
$$
 D\le\min\{m^2-6P,(k+1)m+G\},\qquad
 u(m-u)\le D,\qquad (u-2k-2)(m-u)\le G.                         \tag{5}
$$
Each internal triple gives six successes. In each row at most
$k+1$ failures need not be defective, allowing one diagonal and a
different outside original for each good pair. For the
[two injections](uniform.md#a-direct-injection) take $x,x+t,y\in A$
with $y+t\notin A$. Put $z=\kappa-x-t-y$. Record the failure
$(x,z)$ if $z\in A$ and $(y,x+t)$ otherwise. Both records are
injective with disjoint first coordinates. Charge the first by row
and the second by column to obtain (5).

**A common gap.** The case $k=0$ follows from the all-smooth bound.
Either failure of (3) gives $\eta\ge12$, hence $k\le(n-12)/4$ and
$m\ge60$. In both cases we show
$$
 D<m^2/4,\qquad u\le m/2-\sqrt{15}\quad\text{or}\quad u\ge m-7.
$$
At $u=m-8$ the second rectangle has area
$8(k+\eta-10)\ge2(n-4)\ge G$. Equality in the first inequality
requires $\eta=12$, when the strict bound on $G$ in the second
case below gives $G<2(m-k)<2(n-4)$.

* If $m\ge4k+14$, then $D\le(k+3)m+2k-8\le m^2/4-15$.
  Thus $u\le l=m/2-\sqrt{15}$ or $u\ge m-l$. At $m-l$ the
  second rectangle has area greater than $8(m/2-4)>2(n-4)$.
* Otherwise $k\ge13$ and $W<\eta(m-k)/4$. Now
  $D<(m^2-k^2)/4+6$ and $G<\eta(m-k)/6$. Put $l=(m-k)/2$.
  Any integer strictly between $l$ and $m-l$ raises the first
  product above $l(m-l)$ by at least $k/2-1/4>6$.
  At $m-l$ the second product is $(m-k)(\eta-4)/4>G$.

In both cases concavity excludes $[m-l,m-8]$.

**The coset.** Loss is half a symmetric difference, hence symmetric
and subadditive. Since $2\sqrt{15}>7$, the low-loss translations
form a subgroup. Counting ordered differences gives its order
$h\le m^2/(m/2+\sqrt{15})<2m-12$. Choose a row with fewer than
$m/4$ failures. Any member of $A$ outside its coset has at most
seven common successes with that row, because their completions
differ by a high-loss translation. Its internal defect degree exceeds
$3m/4-k-8\ge5n/16-11/4$. Four such points would give more than
$4(5n/16-11/4)-6>f$ defects. Thus at most $i\le3$ points lie
outside the coset. The coset is closed under completion, since
otherwise each retained row has at most $i$ successes among retained
inputs, giving $D\ge(m-3)(m-6)>m^2/4$.

By the four-step estimate each off-curve point supplies at most
$b=\lfloor(h+45)/8\rfloor$ triples with two retained points. Smooth
outliers cannot do so by closure, nor can a singular point by Bézout.
Each triple using two of the other $k+i$ points uses a pair of them.
Counting cross pairs gives
$$
 \begin{aligned}
 e&\ge (m-i)(k+i)-(k+i)(k+i-1)-2kb\\
  &\ge k(n/2-3k/2-29/4)+i(\eta+1-2i).
 \end{aligned}
$$
The last term is nonnegative. For $3\le k\le(n-12)/4$ the first
term is concave with endpoint values $3(n/2-47/4)$ and
$(n-12)(n-22)/32$, both greater than $n-4$.
For $k=1,2$ it exceeds 20 and $i>0$ would add at least
$\eta-5\ge n-13$. Thus $i=0$. Since $m\ge73$ we have $3b\le m-k$,
so the all-smooth bound gives
$$
 6t_3\le m(m-3)+6+6kb+3k(k-1)\le n(n-3)+6 .
$$
This proves (3).

## Two prices on a common list

Use the [simultaneous deletion of the original one-face ears](fan-stars.md#delete-the-one-face-ears)
in the dual arrangement. A support is dual to an original point.
Retain the pieces with an interior star and at least eight vertices.
Their vertices are distinct across pieces. An interior star of seven
vertices alone has nine chains and zero score. Where there is no
interior star, the [boundary charges](polyfan_curve.md#changing-the-boundary-charges)
already suffice vertex by vertex. Each retained piece is assigned a
cubic by the [twelve supports and propagation](polyfan_cubic.md).
For $v$ vertices and $j$ chains put
$$
 B_p(v,j)=6v-p(j-9)-42.
$$

**Local inputs.** We use the [quadrilateral inequality](polyfan_peak.md)
at 12 and the [boundary inequality](polyfan_curve.md#prices-and-scope)
at 16 on this same list, including reducible pieces. More precisely,
the inputs before paying for reducible pieces are
$$
 \begin{aligned}
 \sum B_p&\ge 6t_3-C_p e+12E_p+\sum_{r\ge4} H_p(r)t_r,\\
 H_p(r)&=C_p\binom r2+4E_p(r-3)-2r(3p-1),\\
 (p,C_p,12E_p)&=(12,64,2238/11),\quad (16,3917/52,11826/52).
 \end{aligned}                                                   \tag{6}
$$
Here $C_p=X_p+4E_p$ is a rate. Equivalently, use the
[local counts](threshold-80.md#local-charges-and-a-projective-obstruction)
with ordinary rate $X_p$, total corner allowance
$4E_p(t_2-3-\sum_{r\ge4}(r-3)t_r)$ and at most $2rt_r$ high rays
at rate $3p-1$. The corner allowance includes the exceptional
unmatched claims at 12. Substituting
$t_2=e-\sum_{r\ge4}\binom r2 t_r$ gives (6).

The cited local notes work in the range $50\le n\le89$. We use
the local matching and boundary statements before their size-dependent
high-line check. In particular we assume the same local restrictions
and matching of claims to offers for every $n\ge75$. We verify the
support lengths and give a separate payment for all high lines below.

A support with $N$ vertices satisfies
$n-1\le2N+e/5$ by $5(i-2)\le\binom{i+1}2$ for integer $i\ge3$.
Thus $N\ge\lceil(4n-1)/10\rceil\ge30$, more than the fifteen vertices
needed by the local tests. A high line of size $r$ satisfies
$\binom r2\le n-4$, so $r<n/4$ and $N>r+2$.

**Extension in price.** Take any $p\ge\max(12,n/12)$. Put
$q=\min(p,16)$ and $\lambda=p/q$. Interpolate (6) linearly at $q$,
keeping the signs. Since $B_0=6v-42$ and each centre occurs at most
once, $\sum B_0\le6t_3$. The identity
$B_p=\lambda B_q-(\lambda-1)B_0$ gives
$$
 \sum B_p\ge6t_3-\lambda C_q e+12\lambda E_q+
                     \lambda\sum_{r\ge4}H_q(r)t_r .
$$
In particular, extrapolation uses an upper bound at zero before
substituting any upper bound for $e$.

**Reducible pieces.** Assign each such piece to one line factor with
$r$ originals. Use the [chain and pair counts](polyfan_split.md#a-chosen-line-factor).
Write $i,d$ for the numbers of chains with pivot on and off the line,
respectively, and put $s=\min(i,r-2)\ge2$. Then $j=i+d$ and
$2v\le sd$. Every retained vertex uses exactly one pivot on the
line and two off it. Each chain with pivot off the line meets
each of the $i$ on-factor chains at most once. Its vertices require
distinct partners on the line, so there are at most $r$ of them.
The two neighbours just beyond the ends are distinct from these
and each other since $N>r+2$. They also
require partners on the line, leaving at most $r-2$ chain vertices.
All pieces assigned to a given line satisfy $\sum v\le r(n-r)/2$,
since each centre uses two distinct pairs across that line and no
pair recurs.

Also $j\ge10$. The interior star has nine supports. Along an
edge-adjacent path to a further face, the first crossing of the rim
gives a tenth support. In the [face table](polyfan_cubic.md#the-twelve-supports)
the vertex across $wu$ is $(1,1,-2)$ with new support $r_{-2}$.
No whole support occurs, by the same chain argument.

We show $6q[B_q/v]_+\le32s-14$. For $s=2$, $j\ge v+2$ gives
$B_q\le(6-q)(v-7)\le0$. Otherwise put $D=j-s\ge d$. Then
$$
 \frac{B_q}{v}\le 6-\frac2s
 \left(q+\frac{42-q(9-s)}{D}\right)
$$
when $qD+42-q(9-s)>0$, which follows from $j\ge10$.
If the numerator $42-q(9-s)$ is nonnegative, the positive part
times $6q$ is at most $27s$ by completing the square. Otherwise
$3\le s\le6$. Use $D\ge10-s$ and $w=s(10-s)$ to get the bound
$3(3w-42)^2/w$. Its four values are
$63,225/2,3267/25,225/2$, each at most $32s-14$.

At both endpoints $H_q(4)>0$ and for $r\ge5$,
$H_q(r)\ge r(32r-78)$. The differences at 12 and 16 are respectively
$(482r-2238)/11$ and $(589r^2+2303r-23652)/104$.
This persists by interpolation. Since $s\le r-2$, $B_p\le B_q$ and
$n\le12p$, the positive scores assigned to each high line sum to at
most $\lambda H_q(r)$, including the zero-cost case $r=4$.

**Demand.** We can now retain only positive scores on integral cubics.
Let $P_p(S)$ be their sum on one smooth set $S$. All pieces on an
integral cubic occur in our family by the twelve-support construction.
With $6t_3=n(n-1)-2e$ we obtain
$$
 \boxed{\sum_S P_p(S)\ge D_p(n)=
 n(n-1)-(2+\lambda C_q)f+12\lambda E_q.}                          \tag{7}
$$
For integer $p$ round the right side up to an integer. The positive
pieces may change with $p$. The family of cubics is fixed.

## How one cubic is charged

The [closed-star lemma](orchard-stars.md) is used in both ranges.
It uses the [actual neighbours and integer labels](fan-labels.md).
Equation (3) ensures an original off each curve. If $a=|S|$ and
$y=a-9$, a positive score requires $a\ge23$ and $y>p$. At real
prices the lemma gives
$$
 P_p(S)\le [y^2+(3-2p)y+p^2/2+6p-36]_+ .                         \tag{8}
$$

At integer prices it also gives one item per contributing class.
An item has an integer size $v\ge24$ no greater than the actual
number of centres in the class. Set $h=\min(a,\lfloor(n+3)/2\rfloor)$
and let $R(v)$ be the first integer $j\ge17$ with
$$
 12v\le j^2+3-\min\{3r(r+2),\,2s(s+3)\},\qquad
 r=(j-a+6)_+,\quad s=(j-h+6)_+ .
$$
Ignore unavailable sizes. Both peaks occur before $2a$, so the
scan can stop there. The item uses at least $w_v=v+R(v)+3$
internal triples and contributes at most $g_v=[B_p(v,R(v))]_+$.
These two bounds hold simultaneously and the costs add across
classes.

Let $U$ be the upper bound on the number of internal triples.
For $a\ge23$ use $\lfloor(a(a-3)+6)/6\rfloor$ by the smooth bound.
On the largest cubic also use (4) and the second bound of (3) when
applicable, rounding down after division. If one item is at most
$A$ and two together are at most $S_2$, then
$$
 P_p(S)\le
 \max_{\substack{i\le A\\w_i\le U}}
 \left(g_i+\left\lfloor (U-w_i)
 \max_{\substack{j\le\min(i,S_2-i)\\ w_j\le U-w_i}}
 \frac{g_j}{w_j}\right\rfloor\right).                             \tag{9}
$$
An empty maximum is zero. Indeed take a largest item $i$. All
others satisfy both inner restrictions, so use the best score per
triple among them. Without extra hypotheses take $A=U,S_2=2U$.
Only ten pairs will need sharper bounds.

## The finite range, 75 through 113

Take the largest smooth set $M$, of size $m$, and $k=n-m$.
At price 12 the demand is positive, so (8) and the positive-piece
condition give $m\ge23$. With (3) this leaves exactly
$$
 75\le n\le113,\qquad 23\le m\le\lfloor(4n+13)/5\rfloor .
$$
Try the integers $12\le p\le19$ using (7). Deduct the bound (9)
on $M$ from the rounded demand and write $D$ for the remainder.
Ignore a price if $D\le0$. For a secondary curve of size $9+x$
write $c(x)$ for (9). A contributing size satisfies
$14\le x\le\min(m-9,k)$ since at most nine points lie in $M$.

**A single interval of sizes.** Give weight one to $M$ and three to
its complement. Then $L=m+9k$ and $z(x)=9+3x$ in (2).
Let $9+y$ be the size of a second largest member of the family,
irrespective of its score. If $D>0$ there must be such a member.

* The least $x$ with $c(x)>0$ satisfying (2) is a lower bound
  on $y$. If none exists the weight comparison has finished.
* If $D>\max c(x)$, some curve besides the largest two must
  contribute. Let $u$ be the least $x$ with $c(x)>0$.
  Outside $M$ the second and that further set occupy at least
  $y+u-9$ points, hence $y\le k+9-u$.

Intersect these bounds across prices. This uses neither monotonicity
of the score nor a common choice of positive pieces.

For example, take $n=76,m=39$, so $k=37$ and $L=372$. At 14
we need $756-294=462$ after the largest curve. The first possible
$x$ in (2) is 29. At 15 the remainder is $558-255=303$,
above the maximum secondary bill 255. Here $u=18$, whence
$y\le37+9-18=28$. Thus the second curve would have at least
38 points and at most 37.

**Ten refinements at price 12.** For the primary only, consider
the pairs in the following table. Set $l=\lfloor(n+35)/2\rfloor$.
$$
 \begin{array}{c|cccc}
 n&75&76&77&79\\ \hline
 m&59,60&57,58,59&59,60,61&62,63
 \end{array}
$$
A positive class using one path three times cannot use a path
longer than $l$, by the [long-path argument](orchard-long.md).
The [one- and two-class bounds](orchard-classes.md) then allow
$$
 A=\left\lfloor (l-6)^2/8+1/2\right\rfloor,\qquad
 S_2=\left\lceil(m-9)^2/8\right\rceil+4 .
$$
The second bound is for *distinct* classes. Each class supplied only
one item in (9), so this suffices even when $S_2<A$.

**Coverage.** The [checker](orchard_two_prices.py) first tries
the unrestricted item bounds. If needed, it tests the hypotheses
of the [arc proposition](orchard-arc.md) or verifies the endpoint
comparisons for the ten refinements and retries (9). The results are

| First contradiction | Pairs |
|---|---:|
| No positive size satisfies (2) | 2106 |
| Incompatible bounds on $y$ | 34 |
| Arc proposition | 21 |
| Total | 2161 |

The ten refinements are included in the first two rows. The arc
proposition applies to 29 pairs in all. Five already fail the
small-complement bound and three more fall in the first two rows,
leaving 21. The proposition uses the four-step projection estimate,
a character sum and matchings at the two extreme angles.

### Finite-range alternatives

One can first check the argument
without the three finite-range geometric appendices. All 21 arc
pairs belong to the existing [75–79](fibres-75.md) or
[80–89](fibres-80.md) angular ranges. For the ten refinements one
can use the corresponding [class bounds](path-bounds.md) in
[path_middle.csv](path_middle.csv). Their entries for one class and for two distinct
classes are at most $A$ and $S_2$, respectively. The mixed case of
two full circles has $m=2N$ and requires
$(N-k)(k-1)\le f$ by the [two-circle count](fan-labels.md#a-lift-for-two-circles).
Here $N\ge29$ and $15\le k\le19$, so the left side is at least
$10\cdot14>f$. These substitutions require only the stated local
conclusions on the indicated pairs. They do not use the old global
incidence calculation.

## From 114 on, two endpoints

We now use only (8) and the first conclusion of (3). No integer
item bounds or angular hypotheses enter. For any admissible price
a convenient lower bound from (7) is
$$
 D=n(n-1)-(2+C)(n-4)+200,\qquad C=\max(28+3p,5p).                \tag{10}
$$
Indeed $C_q\le28+3q$ for $12\le q\le16$ by linearity and
$C_{16}/16<5$. In both cases $12\lambda E_q\ge200$. At $p=\max(12,n/12)$ the demand is positive.
For $p=12$ this follows immediately. For $n\ge144$ at $p=n/12$,
the two values of $D-5n^2/9$ are
$7n^2/36-30n+320$ and $n^2/36-4n/3+208$, both positive.
Thus again $m\ge23$.

**Choose the root.** Put
$$
 x=m-9,\quad t=\sqrt{k},\quad u=\min(x,k),\quad
 p_0=(9t+24)/5,\quad p=\max(p_0,n/12),\quad b=(3t+33)/5.
$$
Since $5k\ge n-13$, $p_0>12$. For a curve of size $9+y$,
the quadratic in (8) is
$$
 (y-5-p/3)(y+8-5p/3)-(p-12)(p+6)/18 .
$$
Positive score requires $y>p\ge5+p/3$. Hence the bill is at most
$(y-5-p/3)_+(y+8-5p/3)_+\le(y-b)_+(y-3t)_+$.
The price $p_0$ places the second root exactly at $3\sqrt k$.

Give weight zero to $M$ and one elsewhere. Now $L=k$ and any
other curve has weight at least $y$. Thus (1) bounds the sum of
$(y^2-9k)_+/y$ over secondary curves by $k$. For $y>3t$ the
ratio of our bill to this summand is $y(y-b)/(y+3t)$, increasing
there. Since $y\le u$, all scores together are at most
$$
 (x-b)_+(x-3t)_+ + k\,\frac{u(u-b)_+}{u+3t}.                   \tag{11}
$$

**The price floor.** If $p=n/12\ge p_0$, then $n\ge144$.
For $x\le k$, (11) is at most $x^2+kx\le n^2/2$.
For $x\ge k$ keep the actual price on $M$ to obtain
$$
 (m-14-n/36)(m-1-5n/36)+(n-m)^2 .
$$
This is convex in $m$. At $(n+9)/2$ and $(4n+13)/5$ it is less
than $(221/1296+1/4)n^2$ and $(119\cdot139/32400+1/25)n^2$,
respectively. Both are below $5n^2/9$.

**The balanced point.** Now take $p=p_0$. Here $D>0$ because
$t\le\sqrt{n-23}$ and both expressions for $n-3-C$ are already
positive at $n=114$ with that upper bound and increase thereafter.
Thus $x>3t$ or every score vanishes. Put $q_0=(n-9)/2$ and
$s=\sqrt{q_0}$. For $k\ge q_0$, we have $x\le k$ and (11) equals
$$
 n\,\frac{(x-b)(x-z)}{x+3t},\qquad z=9-81/n .
$$
Replacing $t$ by $s$ in this expression only increases it. Put
$b_s=(3s+33)/5$. From $x=q_0$ down to $x$, this relaxed bound
divided by $n$ decreases by
$$
 (q_0-x)\left(1-\frac{(b_s+3s)(3s+z)}{(q_0+3s)(x+3s)}\right)
 \ge(q_0-x)\left(1-\frac{18s+33}{10s^2}\right),
$$
using $x\ge3s$ and $z\le9$. The demand divided by $n$ decreases
by at most $9(t-s)\le9(q_0-x)/(2s)$. The first coefficient is
larger since $10s^2>63s+33$ for $s\ge7$. This reduces the
comparison to $x=k=q_0$.

**Concavity on the other side.** For $k\le q_0$ we have $u=k$
and (11) becomes
$$
 (x-b)(x-3t)+t^3(t^2-b)/(t+3),\qquad x=n-9-t^2 .
$$
For each branch in (10) let $G$ be the algebraic difference between
that demand with $p=p_0$ and this expression. At fixed $n$,
$$
 5G''(t)=20n-306-120t^2+\frac{1134}{(t+3)^3}<0
$$
since $5t^2\ge n-13$ gives $5G''\le6-4n+1134/(t+3)^3$ and
$n\ge114$. The smaller of the two concave differences is concave
as well. We compare both algebraic expressions on the entire
interval, even if an endpoint would have activated the price floor.
It suffices to check $n=2t^2+9$ and $n=5t^2+13$.

Write $R=63t^2/(t+3)$. At the balanced end $n=2t^2+9$ the larger
rate is $5p_0$ and
$$
 5G=10t^4-54t^3-87t^2-324t+710+R .
$$
The first four terms divided by $t^2$ increase. At $t^2=52.5$
we have $7.2<t<7.25$, giving the lower bound
$525-54\cdot7.25-87-324/7.2>0$.

At the other end $n=5t^2+13$ the two expressions are
$$
 \begin{aligned}
 5G_1&=40t^4-45t^3-543t^2-270t-166+R,\\
 5G_2&=40t^4-135t^3-83t^2-432t+662+R .
 \end{aligned}
$$
Again divide the first four terms by $t^2$. At $t^2=101/5$ we
have $4.4<t<4.5$. The two increasing expressions are bounded below
by $808-45\cdot4.5-543-270/4.4>0$ and
$808-135\cdot4.5-83-432/4.4>0$. Moreover $R$ increases and
$63\cdot20.2/7.5>166$. All terminating decimals here are exact
rationals. This proves both endpoint inequalities and finishes the
conditional upper bound.

## Reproduction

Run from the repository root with Python 3.9 or later.

~~~sh
python -B research/triples/orchard_two_prices.py
python -B research/triples/audit_orchard_two_prices.py
~~~

Both checks use only the standard library. The first reads no data
files. It verifies the finite arithmetic and the parameter ranges
of the lemmas. Leave Python assertions enabled.

The [second check](audit_orchard_two_prices.py) does not import the
first. It packs integer items exactly, fixes each possible second
size before choosing the price, and uses the existing class and
angular inputs described above. Only the ten pairs of class bounds
are read from a file. Its counts are 2130 ordinary, 10 class and
21 angular cases.

It also checks the curvature identity and the signs of the three
endpoint polynomials. Clearing $t+3$ gives degree at most five in
$t$ and, at fixed $t$, at most two in $n$. Six exact evaluations
in $t$ and three in $n$ therefore suffice for the identity checks.
At each endpoint the script verifies positivity of every Horner
prefix at a rational lower bound for $t$, which implies positivity
throughout the half-line by induction.

The scripts do not verify the real geometry, the hypotheses behind
(6), or the derivation of the class and arc bounds. The analytic
inequalities outside the polynomial checks are proved above.
