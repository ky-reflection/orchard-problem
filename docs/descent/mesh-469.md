# Fractional payments down to 469

Conditional on the geometric reductions below, the real orchard upper bound
$$t_3(n)\le \lfloor n(n-3)/6\rfloor+1$$
holds from 469. Here we treat $469\le n\le491$. Use [the oval argument](oval-492.md) starting at 492. The construction and all-smooth case are in the [reference manuscript](../derivations.tex).

## A cap of 110

Use the same strips, accounting and notation as [the moment argument](moment-648.md), in a putative violation. In particular
$$t+6y+X\le n-4,\qquad\sum J_p=10B+U\le106n-784-420y-87X.$$
The [initial caps](descent-376.md#a-uniform-cap) give 124 on an irreducible conic and 140 on an integral cubic, since $141(n+20-141)>106n-784$. The longest line has $L\le31$ by $\binom{32}2>487$.

We adapt the [shared factor comparison](cap-below-574.md#interior-pivots-and-shared-factors) at the lower endpoint. Suppose a largest integral cubic $C$ has $a\ge111$ original points including any singularity. Put $k=n-a$. A strip has at most 139 partners so all pivots cost at least 40 by $468-3(139-10)=81$. Exterior pivots cost at least $a+b$ by Bézout, and at least $a+3$ since $468-2(139-10)>143$. For $125\le a\le140$, $(a+3)k+40a-(106n-784)\ge102$ by concavity in $a$ and monotonicity in $n$. Thus $a\le124$.

A clean pivot avoids lines of size at least four. Its strips now have at most 123 partners by [the factor tests](one-sided-strips.md#a-strip-with-only-four-seed-rows). A clean exterior pivot costs at least $a+4$ by $468-3(123-10)=129$. Allowing one unit less for each unclean exterior pivot gives
$$0\ge(a-102)k-66a+784+(87-1/2)X+416y.$$
The first three terms are at least $-4760$ even on $106\le a\le124$, so $X\le55$ and $L\le11$.

For $Q=70,80$ a clean interior pivot with $J<Q$ must have a strip on $C$, since otherwise $a-1\le 8b+u$. Reserve one such strip. The remaining $m=b-1$ strips have $u\le Q-11-10m$ actual omissions at the pivot. Since $k\ge345$ and $k\le123m+u$, we have $m\ge3$. For two such pivots let $j$ count shared distinct nonlinear factors other than $C$ and $A$ bound the size of each factor. By the cited comparison,
$$k-u-u'-2X/5\le j(A-2)+9(m-j)(m'-j).$$
The term $2X/5$ allows every original point on a line of size at least six. Each shared factor contains both pivots. Fix a member of minimum $m$. If comparison with every other member requires $j\ge j_0>0$, there are at most $1+\lfloor8m/j_0\rfloor$ members since each factor meets $C$ in at most eight other points.

| $Q$ | $A$ | min $m$ | lower bound on left | upper bound if $j<j_0$ | $j_0$ | total loss at most |
|---:|---:|---:|---:|---:|---:|---:|
|70|124|3|265|194|2|390|
|70|124|4|285|230|2|340|
|70|124|5|305|225|1|410|
|80|112|3|279|200|2|520|
|80|112|4|299|245|2|510|
|80|112|5|319|290|2|420|
|80|112|6|339|335|2|250|

In the first three rows use $k\ge345$, $X\le55$, $m'\le5$. Each member loses at most $Q-10-10m$. For all unclean pivots allow a loss of $40(4y+X/2)$. The resulting inequality is
$$0\ge(a-102)k-36a+784-410+67X+260y.$$
The right side is at least 222 for $113\le a\le124$ and at least 270 for $111\le a\le112$ if $X\ge10$. Thus only $111\le a\le112$ with $X=0$ remains. Here $k\ge357$ and no clean pivot has a conic strip. Use the last four rows with $m'\le6$. This yields
$$0\ge(a-102)k-26a+784-520+260y\ge600.$$
So every integral cubic contains at most 110 original points. In particular each has an exterior point.

## New weights and the diagonal

Use the [fractional payments](mesh-price.md) for actual strips on one integral cubic, now writing $a$ for its number of smooth original points. At $a\le60$ the price per occurrence is at most $30.5$. For $61\le a\le110$ it is $5a/8-7$. Count only this second group in $M=\sum M_C$, $I=\sum m_C$. Put
$$d=56/5,\quad w_C=M_C/(a-d),\quad W=\sum w_C,\quad V=8W/5.$$
We have $V\le I$ and $M\le(110-d)W=247V/4$. As in the [shallow column argument](shift-593.md#the-shifted-moment-and-its-diagonal),
$$M_C\le a(a-1)-6m_C,\qquad
(a-9)w_C\le\frac{(a-9)a(a-1)}{a-8/5}\le163(a-d)-4910.$$
After clearing the positive denominator the last difference has second derivative $346-6a<0$ and endpoint values $4989/25,62074/25$. Weighting every smooth original point of $C$ by $w_C$, Cauchy and Bézout give
$$\boxed{(M+7V)^2\le n(225V^2/64+163M-4910\cdot5V/8).} \tag{1}$$

## Both sides of the price intersection

Use $p=31,46$ in the [common price calculation](moment-648.md#4-the-common-reference-price). Over price 31, off-conic pivots contribute at most $(85/116)491(4y+X/2)\le1440y+180X$. Other reducible strips have positive excess only for $20\le L\le31$. For $20\le L\le24$ use $30(2L-39)\le\binom L2\le X$ and $B\le4834-8X\le3314$. For $25\le L\le31$ use $20(2L-39)\le X$ and $B\le2434$. Thus $122X$ covers this second group. The resulting allowance $1440y+302X$ fits the deductions $1592.1y+333X$ at 31, and the latter increase at 46.

With $B_0=9.95n-75.8$, $H=n^2-96.1n+668.4$, we obtain
$$M\ge H+p(I-B_0)\ge H+p(V-B_0)=g_p(V).$$
Here $g_{31}(2.3n)>142.05n$ and $61.75\cdot2.3=142.025$, forcing $V>2.3n$. Use 31 for $V\le B_0$ and 46 above. The left side minus right side of (1) is increasing in $M$ from $142.05n$. At $M=g_p(V)$ it is concave on the left and convex on the right. At $2.3n$ and $B_0$ it is positive, and its right derivative at $B_0$ is positive. This contradicts (1). At 468 the comparison $20g_{31}(2.3n)-2841n$ gives $-7964$. This only limits the chosen proof.

## Verification boundary

The [rational check](check_469.py) and [log](mesh-469.log) give the endpoint values. The [Lean file](../../research/orchard_469.lean) uses $Y=20M$, $Z=20I$ and a positive integer $c$ with $z=20cV=32cW$ integral. The expression 'cleared' at $(n,Yc,z,c)$ is the difference in (1) multiplied by $(160c)^2$. It takes the accounts, weight bounds and (1) as hypotheses. It proves the price and polynomial implications and uses the earlier arithmetic for every $n\ge492$. The reduction of real configurations to these hypotheses, including the pencil argument and the fractional payments, and the construction lower bound remain outside Lean. Run with Lean 4.36.0 from this directory.

~~~sh
lean -R github/research -o orchard_descent.olean ../../research/orchard_descent.lean
LEAN_PATH=. lean -o orchard_492.olean orchard_492.lean
LEAN_PATH=. lean orchard_469.lean
~~~
