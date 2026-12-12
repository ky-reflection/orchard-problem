# A common price for cyclic and incomplete classes

Research draft. Under the same geometric and discharging hypotheses as [the weighted incidence proof](moment-648.md), this extends the proposed real orchard range to **529 through 573**. The [574 proof](chord-574.md) and its predecessors cover larger sizes. In particular this does not assume that a finite subgroup in the smooth locus of a real cubic must be cyclic. We only order the orbits of one step at a time.

## 1. Cap 105 by two families of inexpensive pivots

Use the notation of [the two prices](moment-648.md#1-the-two-prices-and-the-starting-cap). In particular $J=10B+U\le106n-784-420y-87X$, with individual prices $J_p=10b+u$. By the [initial bounds](descent-376.md#a-uniform-cap) an integral cubic has at most 134 original points since $135(n+20-135)>106n-784$, and the conic cap is 124. The maximum line size is at most 34. Let $a$ be the original point count of a fixed integral cubic. At any exterior pivot $J_p\ge a+b$.

* A strip covers at most 133 partners. Thus all pivots cost at least 40 and exterior pivots at least $a+4$ in the range $120\le a\le134$, since $528-3(133-10)=159$. At both endpoints $(n-a)(a+4)+40a>106n-784$ already at 529. Concavity in $a$ gives cap 119.
* Now every strip covers at most 124 partners, hence all pivots cost at least 50 by $528-4(124-10)=72$. For $116\le a\le119$ the exterior price remains at least $a+4$. Testing $(n-a)(a+4)+50a$ gives cap 115.

Suppose $106\le a\le115$. If $X\ge40$ the same test gives a contradiction, with margin at least $4\cdot529-60\cdot106+784+87\cdot40=20$. Otherwise take the reference prices $a+6$ outside and 80 inside. The margin before losses is
$$(n-a)(a+6)+80a-106n+784+420y+87X\ge566+420y+87X,$$
by checking the endpoints. A pivot off all lines with at least four points is clean. Allow $30(4y+X/2)$ for unclean pivots.

Compare two clean members in the same family with $b,b'$ strips, using their distinct nonlinear factors. On the selected points off lines of size at least five their common zeros number at least $n-\lfloor X/2\rfloor-u-u'$ by the [factor test](one-sided-strips.md#a-strip-with-only-four-seed-rows). If they share $j$ factors the upper bound is
$$9bb'\quad(j=0),\qquad 2+j(A-2)+9(b-j)(b'-j)\quad(j>0).$$
Here $A=115$ for $X=0$ and $A=124$ otherwise. Every common factor contains both pivots. Apply Bézout only after removing all common factors. For a fixed member, if every comparison forces $j\ge J_0\ge2$, counting pairs among its factors bounds the family size by $1+\lfloor 8\binom b2/\binom{J_0}2\rfloor$.

**Exterior family.** Members below $a+6$ have $4\le b\le5$ and $u\le80$. Thus the overlap is at least $529-19-160=350$, forcing $j\ge3$ since $j\le2$ gives at most 327. There are at most 27 members, each losing at most two units.

**Interior family.** Members below 80 have $5\le b\le7$, $u\le79-10b$. Fix one of smallest $b$. The table uses the lower bound at $b'=b$ and the upper bound at $b'=7$, by monotonicity. For each row the excluded positive $j$ need only the two endpoints by convexity. The bound at zero is included.

| $X$ | $b$ | Minimum overlap | Largest excluded upper bound | Required $j$ | Members at most | Loss at most |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 5 | 471 | 413 | 4 | 14 | 420 |
| 0 | 6 | 491 | 449 | 4 | 21 | 420 |
| 0 | 7 | 511 | 485 | 4 | 29 | 290 |
| 10 to 39 | 5 | 452 | 381 | 3 | 27 | 810 |
| 10 to 39 | 6 | 472 | 426 | 3 | 41 | 820 |
| 10 to 39 | 7 | 492 | 471 | 3 | 57 | 570 |

At $X=0$, $54+420<566$. At positive $X$, $54+820<566+72\cdot10$. These exhaust the possibilities and prove the cap.

## 2. A common linear bound

Let $a$ now count the original smooth points of an integral cubic. Use the same assigned directions $M_C$ and number $m_C$ of occurrences as in the [moment proof](moment-648.md#3-the-weighted-moment). We claim
$$4M_C\le(3a-46)m_C\quad(65\le a\le105),\qquad M_C\le37m_C\quad(a\le64).$$

For $a\ge65$ split by class as in [the three-colour rule](merging-research.md). The [arc estimate](repeated-arcs.md) covers a single coset or several incomplete cosets, at price $2a/3-15/2$. [One complete orbit and three distinct cosets](complete-orbits.md) have price $2a/3-8$. Both fit $(3a-46)/4$. For two complete orbits of order $N$ the [reflection bound](shift-593.md#two-complete-cycles) is $3N/2-23/2$ for $25\le N\le52$ and the basic bound is $4N/3$ below 25. These fit since $2N\le a$. At $a\le64$ apply the same estimates with 65 replaced by the padded cap 64 in all the class bounds. Their maximum is $73/2<37$.

For the large cubics put
$$v_C=\frac{4M_C}{3a-46},\qquad V=\sum v_C,\quad M=\sum M_C,\quad I=\sum m_C.$$
Thus $V\le I$ and $4M\le269V$. Distinct assignments and the [six shallow directions per occurrence](shift-593.md#the-shifted-moment-and-its-diagonal) give $M_C\le a(a-1)-6m_C$. Consequently
$$v_C\le\frac{4a(a-1)}{3a-22},\qquad
9(a-9)v_C\le\frac{36(a-9)a(a-1)}{3a-22}\le670(3a-46)-51350.$$
The last comparison after multiplication by $3a-22$ has second derivative $12780-216a<0$ and endpoint margins 480 and 22320.

Weight the smooth locus of each of the counted cubics by $v_C$. The sum of the point weights is $(4M+46V)/3$. Cauchy and the at most nine common points per pair give
$$\boxed{Q(M,V)\le0,\qquad Q(h,v)=(4h+46v)^2-n(81v^2+2680h-51350v).}$$

## 3. Using the weight directly

Use $B_0=199(n-4)/20-36$ and $H=n^2-96.1n+668.4$ as before. At either price $p=37,52$ the deductions of [equation (3)](moment-648.md#4-the-common-reference-price) are at least $1813y+381X$. The reducible excess at price 37 is absorbed as follows.

* For a conic with pivot off it the excess is at most $(79/116)573(4y+X/2)\le1562y+196X$.
* Otherwise it is zero unless $23\le L\le34$ where $L$ is the largest line size. Then $X\ge253$, $B\le3630$ and $2L-45\le\binom L2/24$ by the endpoint at 34 and monotonicity of the difference. Thus $152X$ suffices.

This gives $M\ge H+p(I-B_0)\ge H+p(V-B_0)$ at both prices. The last expression, denoted by $g_p(V)$, allows us to eliminate the integer count $I$ entirely.

Since $4g_{37}(47n/20)>269\cdot47n/20$ and $4M\le269V$, we have $V>47n/20$. Hence $g_{37}(V)>158n$. On $h\ge158n$, $v\ge0$, the function $Q(h,v)$ increases in $h$. At $47n/20\le v\le B_0$, $Q(g_{37}(v),v)$ is concave since $194^2<81n$. Both endpoint evaluations are positive. Above $B_0$, $Q(g_{52}(v),v)$ is convex since $254^2>81n$, with positive derivative at $B_0$ and the same positive central value. The endpoint polynomials and right derivative have strictly positive coefficients in $n-529$. This contradicts $Q(M,V)\le0$.

See [exact checks](check_slope.py) and [output](slope.log). At 528 the central test is negative. This is a limitation of these prices, without any implication that a configuration violating the formula exists.
