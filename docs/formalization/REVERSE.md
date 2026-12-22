# The real orchard maximum from 875

[Proof map](PROOF_MAP.md) · [The bound from 986](RIMS.md) · [Real definitions](REAL.md)

For every $n\ge875$ the [maximum theorem](../../Orchard/ReverseUpper.lean)
proves that the greatest number of exact three-point lines in a set of
$n$ distinct real points is $\lfloor n(n-3)/6\rfloor+1$. Its only
hypothesis is the lower bound on $n$. Together with the
[19-point obstruction](../../Orchard/NineteenResult.lean), the least
threshold is now in $[20,875]$.

Only $875\le n<986$ needs a new proof. In a violation take the witnessed
strips of [the previous count](RIMS.md). Keep the defect count $D$, the
number $H$ of points on high lines, the cost $X$ of lines of size at
least five and the total strip price $J=\sum_p(8b_p+h_p)$. We use

$$J+288+90H+22X\le90D,\qquad D\le n-4.$$

## The size of a support

A line of size 38 or more gives $X\ge703$, hence $J\le75(n-H)$.
At the minimum-price pivot off the high lines this contradicts the
[whole-strip test](../../Orchard/WholePrice.lean) with $t=9$.
Thus the maximum line size is at most 37.

For a full cubic without a line component write $a$ for the number of
all original zeros. Apply the [population test](QUADRILATERALS.md#three-more-points-and-rounding-at-each-exterior-original)
with $(C,J_0)=(90,648)$. Each row uses a lower bound $r$ on the
price of any pivot off the high lines. The last column gives a bound
on partners per strip there, using $2m+3\le a$ on a cubic with $m$
columns and the separate bound 74 on reducible supports.

| $r$ | Test $A$ | Size excluded by rounding the exterior price | Conclusion |
| ---: | ---: | --- | --- |
| 0 | 116 | $a=115$ costs 103 outside | $a\le114$, span at most 110 |
| 64 | 105 | $a=104$ costs 93 outside | $a\le103$, span at most 100 |
| 72 | — | $a=103$ costs 92 outside | $a\le102$, span at most 98 |

Each next $r$ follows from $n-1\le sb_p+h_p$ at the indicated span
$s$ and the fact that $b_p$ is integral.
[The size proof](../../Orchard/CrossCap.lean) leaves $a=102$ for a
separate argument.

### The cut at 102

Let $I$ be these 102 zeros. For $p$ outside $I$, the
[exterior row bound](../../Orchard/StripExteriorRows.lean) implies
$102\le9b_p+|I\cap U_p|$ where $U_p$ is the set of holes at $p$.
If $c_p=8b_p+h_p\le91$, then $b_p=11$, $h_p=3$ and all three holes
belong to $I$. The [partners occur in pairs](../../Orchard/ArcRangeParity.lean),
even when strips overlap. Thus $c_p\equiv n-1\pmod 2$. The defect
degree $d_p$ has the same parity, so here it is odd. Every defective
neighbour is a hole. Writing $e_p$ for the number of such neighbours
in $I$ gives

$$275\le3c_p+2e_p\qquad(p\notin I).$$

At $p\in I$, the span bound 98 and $d_p\le h_p$ give
$216+2d_p\le3c_p$ off the high lines. Adding 270 on the right covers
any pivot on high lines too. These [two pointwise estimates](../../Orchard/CrossCut.lean)
use the same strips. The sum of $e_p$ outside is exactly the defect
cut, and the sum of $d_p$ inside is at least that cut. Hence

$$275(n-102)+216\cdot102\le3J+270H\le270n-1944,$$

which fails already at 875. This proves [the cap 101](../../Orchard/CrossPopulation.lean)
for all zeros, and in particular for the smooth originals.

## Ordering a pair in both directions

Let $r(p,x)$ be the [maximum number of columns](../../Orchard/CrossHeight.lean)
of a strip at $p$ containing $x$ in a column with at least two columns
to spare on each side. Set the maximum to zero if no such strip exists.
Use $K=16$, $B=23$, $T=34$, $R=T-B=11$ and $C=1277$. Write
$v(u)=\max(0,\min(T,u)-B)$. For each ordered pair of distinct points use

$$
w(p,x)=\max(0,K_p+v(r(x,p))-v(r(p,x))),
\qquad K_p=\begin{cases} K & p\text{ off high lines},\\0 &\text{otherwise}.\end{cases}
$$

In the [double sum](../../Orchard/CrossLedger.lean) the two score
terms cancel exactly before truncation. Hence
$\sum_{p\ne x}w(p,x)\ge(n-H)(n-1)K$. The maximum in the definition
of $r$ allows repeated occurrences of a partner. It is the same
function on both sides of the cancellation.

For a strip of $m$ columns the outgoing scores total at least
$(2m-8)v(m)$. The reverse scores are bounded by $2mR$. For $m>37$
and a pivot off high lines the support is a line-free cubic. The
[fourth smooth row](../../Orchard/OneSided.lean) gives $2m+4\le101$.
The four partners in the first and last columns cost at most $4R$.
For the others a nonzero reverse width has a witness of depth two.
[Ten common points](../../Orchard/CrossTen.lean) put its region on the
same cubic, and the two progressions have the same step up to sign.

### A finite bound for the reverse scores

Set $u=101-2m$, $j=m-1-i$ and $1\le i\le m-2$.
When $u<m$, the [two gaps](../../Orchard/StripGap.lean) from the pivot
in the two step directions have lengths $k,l\ge2$ with $k+l\le u+1$.
Each direction first meets the beginning of one string, the end of
the other, or a missing label. For the corresponding two return
extents $a,b$ the [three alternatives](../../Orchard/ClipLocal.lean)
are respectively

$$
a<k+i,\quad 2b<k+i
\qquad\text{or}\qquad
2a<k+j,\quad b<k+j
\qquad\text{or}\qquad
a,b<k.
$$

The reverse step interchanges the strings. The return width is at
most one plus the two extents. For widths $s,t$ each at most $M$
and with $s+t\le L$, their total score is at most
$\min(2R,\max(v(M),L-2B))$. This accounts separately for the
case where a score is zero. The [nine comparisons](../../Orchard/ClipAccount.lean)
with the [centred sum](../../Orchard/ClipTrim.lean) give the following
bound $P$ for the non-endpoint partners. Here divisions in arguments
of the functions are floored.

* If $u\ge m$, take $P=2(m-2)R$.
* Otherwise use the largest of the following three sums.

$$\begin{aligned}
 &(m-2)\big(R+v((m+u)/2)\big),\\
 &\sum_i\min\left(2R,\max\left(v((3i+2u-1)/2),
       \lfloor(6i+3u+1)/2\rfloor-2B\right)\right),\\
 &\sum_i\big(v(i+u)+v((i+2u-1)/2)\big).
\end{aligned}$$

The [strip account](../../Orchard/CrossTerms.lean) thus uses
$U(m)=\min(2mR,4R+P)$. The two [kernel calculations](../../Orchard/CrossChecks.lean)
verify

$$
\begin{aligned}
2mK+2mR&\le C+(2m-8)v(m) &&(5\le m\le37),\\
2mK+U(m)&\le C+(2m-8)v(m) &&(5\le m\le48).
\end{aligned}
$$

At a high pivot it suffices that $2mR\le C+(2m-8)v(m)$, which holds
for every $m\ge5$ by the constant score on the tail.
Every strip therefore pays at most $C$.

## The integer gap

Holes each cost at most $K+R$. Since $w$ is nonnegative, taking
the union of partners can only decrease the sum of the strip bounds.
The [pivot account](../../Orchard/CrossNet.lean) and $d_p\le h_p$ imply

$$8\sum_{x\ne p}w(p,x)+(C-8(K+R))d_p\le Cc_p.$$

Summing and using $\sum d_p=2D$ gives the
[global inequality](../../Orchard/CrossBill.lean)

$$128(n-H)(n-1)+2122D\le1277J.$$

Substitute $J\le90D-288-90H$, then $D\le n-4$. The left side minus
the available right side is at least

$$8+936H+(n-875)(128(n-H)-936).$$

Since $J\ge0$ implies $90(n-H)\ge648$, this expression is positive.
The [final comparison](../../Orchard/ReverseUpper.lean) also derives
$n-H\ge8$ from the inequalities alone. The entries are
`Orchard.upper_from_875`, `Orchard.maximum_from_875` and `Orchard.least_le_875`.
No classification or enumeration of real configurations is assumed.
