# A cubic cap of 105 from 470 through 573

Research draft, conditional on the geometric inputs of [the moment argument](moment-648.md). Assume a violation of the real orchard formula with $470\le n\le573$. Then **each integral cubic contains at most 105 original points**, including a possible singular point. We use the [initial component bounds](descent-376.md#a-uniform-cap), the first switching price, the factor tests, the local crossing and endpoint comparisons, and the step and coset descriptions. The only intersections needed below are between individual curves.

Write $y=t_4$, $X=\sum_{i\ge5}\binom i2t_i$. At a pivot write $J=10b+u$ for strips and actual omitted partners. We have
$$\sum J\le106n-784-420y-87X.$$
Call a pivot clean if it avoids all lines with at least four points. There are at most $4y+X/2$ unclean pivots. At most $2X/5$ original points lie on lines with at least six points.

Fix an integral cubic $C$ with the largest number $a\ge106$ of original points. Call its points interior and the other $k=n-a$ points exterior throughout. Every exterior pivot costs at least $a+b$ by Bézout. The conic and cubic caps start at 124 and 140, since $141(n+20-141)>106n-784$. The largest line size $L$ is at most 34. By the [factor tests](one-sided-strips.md#a-strip-with-only-four-seed-rows), a strip has at most $\max(a-1,124,2L)$ partners, at most $\max(a-1,2L)$ at a clean pivot. In particular every pivot pays at least 40, using $469-3(139-10)$ for $b\le3$. Every exterior pivot pays at least $a+3$ by the same test at $b\le2$. Now
$$(a+3)(n-a)+40a>106n-784\qquad(125\le a\le140)$$
by concavity in $a$ and checking the endpoints at 470. Thus $a\le124$.

Every clean exterior pivot now pays at least $a+4$, using $469-3(123-10)=130$ at $b\le3$. Write $Z_i,Z_o$ for the interior and exterior unclean counts. Consequently
$$0\ge (a-102)k-66a+784+87X+420y-Z_o.$$
The first three terms have minimum $-4756$ at $a=106,n=470$, by concavity. This excludes $X\ge56$ and gives $L\le11$.

## Interior pivots and shared factors

An interior pivot with $J<80$ uses a strip on $C$, since otherwise $8b+u\ge a-1$. Reserve one such strip, leaving $m=b-1$ strips. At a clean pivot with $J<Q$, for $Q=70$ or $80$, these strips cover at least $k-u$ exterior partners, with
$$u\le Q-11-10m,\qquad k\le (a-1)m+u.$$
In particular $m\ge3$. Keep the distinct nonlinear factors other than $C$ of these remaining strips. They pass through the pivot and cover the exterior partners except possibly those on lines of size at least six. This follows from the clean conic case of the factor tests.

Compare two such pivots with parameters $m,m'$ and omissions $u,u'$. For $j$ common factors and a size cap $A$ for those factors,
$$k-u-u'-2X/5\le j(A-2)+9(m-j)(m'-j). \tag{1}$$
Each common factor contains both interior pivots. Outside their union, sum the pairwise Bézout bounds between the two remaining lists. With a fixed member of minimum $m$, if (1) requires $j\ge j_0>0$ for every comparison, there are at most
$$1+\lfloor 8m/j_0\rfloor \tag{2}$$
members. Indeed each factor of the fixed list intersects $C$ in at most eight points besides its pivot.

First take $Q=70$ and $A=124$. Here $3\le m\le5$ and the left side of (1) exceeds $346-58-23=265$. If the minimum $m$ is 3 or 4, $j\le1$ gives at most $\max(180,122+108)=230$. Thus (2) allows 13 or 17 members with losses below 70 of at most 30 or 20 each. For minimum 5, $j=0$ gives only 225, so allow 41 members losing at most 10 each. In total the interior price is at least $70a-410-30Z_i$. Combining with the exterior price yields
$$0\ge (a-102)k-36a+784-410+67X+260y.$$
Here and below $40(Z_i+Z_o)$ fits $20X+160y$. For $113\le a\le124$ the right side is positive by concavity, checking the endpoints at 470. For $106\le a\le112$ it is positive at $X\ge31$ by the same check. Hence $a\le112$, $X\le30$, and $k\ge358$.

Now take $Q=80$. We have $3\le m\le6$, and $m=3$ is impossible at $a\le108$ since $3\cdot107+39<362$.

* For $X>0$ use $A=124$. At minimum $m=3,4$ the left side is at least $358-78-12=268$ while $j\le1$ gives at most $\max(216,122+135)$. At minimum $m=5,6$ the left side is at least 308 or 328 respectively, excluding $j=0$ with bounds 270 or 324. Thus the total clean loss below 80 is at most $\max(13\cdot40,17\cdot30,41\cdot20,49\cdot10)=820$.
* For $X=0$ there is no conic at a clean pivot. Use $A=a\le112$. The table gives a lower bound for $j$ and the loss from (2).

| Minimum $m$ | Required $j$ | Members at most | Loss at most |
|---:|---:|---:|---:|
|3|2|13|520|
|4|3|11|330|
|5|3|14|280|
|6|2|25|250|

Indeed at $m=3,4,6$ the left sides are at least $280,300,340$ while the largest excluded right sides are at most $200,292,335$. At $m=5$ and $m'=5,6$ compare $320,330$ to $301,328$ respectively. The right side is convex in $j$, so checking zero and the largest excluded $j$ suffices.

At $a=106$, $X=0$ improve the row $m=4$. If some such member has $u\le13$, fix it. For $m'=4,5,6$ the left sides are at least $322,332,342$, while $j\le3$ gives at most $321,330,339$ using $A=106$. Thus only nine members are possible, losing at most 270 in total. Otherwise all members pay at least 60, giving loss at most 220. Hence for $X=0$ the total clean loss is at most 280 at $a=106$, 330 at $107\le a\le108$, and 520 otherwise.

## The moment restricted to exterior pairs

Let $B$ count exterior strip occurrences, $O$ count omitted directions from exterior to exterior, and $I$ count integral occurrences among $B$. The exterior cost is at least
$$ak+B+O,$$
since at most $9b$ interior partners are covered at each exterior pivot. We claim
$$S=B+O+kZ_o/20> xk,\qquad
x=\begin{cases}25/4&a=106,\\29/5&107\le a\le112.\end{cases} \tag{3}$$

Use the [ten-slot crossing count](merging-research.md#retaining-the-endpoint-credit) only on exterior pairs. As in [the moment argument](moment-648.md#2-counting-the-two-directions-at-an-intersection), a deep integral direction facing a different cubic needs an endpoint in reverse, with at most one extra charge per endpoint, including reducible reverse strips. This uses the local hexagons with at least one integral cubic. We allow two extra slots per strip without any global reimbursement. With $M$ counting deep integral directions facing the same cubic on these pairs,
$$k(k-1)\le 10I+M+30(B-I)+2O+kZ_o.$$
Indeed reducible strips other than an off-conic pivot have at most $2L-8\le14$ deep slots. All off-conic pivots are unclean and have at most $k$ assigned exterior directions each.

For an integral strip cubic $D$ let $d$ count its **exterior smooth points**, $m_D$ its exterior occurrences. Write $M_D$ for its contribution. We need
$$M_D\le (69/100)d\,m_D,\qquad M_D\le d(d-1). \tag{4}$$
The second follows by single assignment. In each [three-colour class](merging-research.md#three-colours) the original count with $v$ distinct exterior users gives $2v/3$ per occurrence, sufficient since $v\le d$. Labels and circular positions throughout are those of the full original set. The endpoint step comparison still holds when only exterior directions are counted.

For [two complete cycles](shift-593.md#two-complete-cycles) of order $N$, write $r,s$ for the distinct exterior users on $P,Q$ in the class. Then $9\le N\le56$ and $d\ge2N-9$ since $D\ne C$. At $N\le24$ the [basic two-cycle price](merging-research.md#counting-only-the-deep-directions) $(N-7)(3N-8)/(2N-7)$ is at most $0.69(2N-9)$ by clearing the denominator and checking the endpoints by concavity. For $25\le N\le44$ use the [sharper price](shift-593.md#two-complete-cycles) $3N/2-23/2\le0.69(2N-9)$. Both proofs apply to any subfamily of users.

Assume $45\le N\le56$. If $s\le0.69(2N-9)/2$, then even $2rs+s^2\le2s(r+s)$ suffices. Otherwise allow eight for each extra occurrence at $P$ since its first occurrence has at most $N-8$ deep partners and the total at one user is at most $N$. Before this allowance, bound the three directed counts by
$$r(N-8),\qquad s(r-7)+8(N-r),\qquad s(s-7)+7(N-s).$$
For the last two, a $Q$ user excludes seven positions in each cycle across all occurrences. A missing $P$ position belongs to at most eight forbidden sets by solving $2q=\sigma-p-i$ modulo $N$ for $-3\le i\le3$. A missing $Q$ position belongs to at most seven by translation. This counts absent users, including the points on $C$.

Put $h=2N-r-s$ and $z=N-s$. The sum of the three bounds minus $0.69(r+s)^2$ is
$$0.24N^2-22N+(0.76N+16)h-0.69h^2+z(5-N+h).$$
For $h\le9$ this is negative. The first four terms increase up to $h=9$ and are convex in $N$ there, with negative values at 45 and 56. The last term is nonpositive.

For $h>9$ use $0.69(2N-9)$ per user. At fixed $s$ the sum of the three bounds minus this price times $r+s$ is affine in $h$ with slope
$$9.79-0.62N+z<12.895-0.31N<0,$$
since $s>0.69(2N-9)/2$. Its value at $h=9$ is negative for every $z\ge0$ by the preceding calculation. This proves (4) since $d\ge\max(r+s,2N-9)$.

## Final comparison

Weight the $d$ exterior smooth points of $D$ by $M_D/d$, ignoring zero contributions. Cauchy on the $k$ exterior points and pairwise Bézout give
$$M^2\le k\big(9(0.69I)^2+(a-9)M\big).$$
Write $c=a-9$ and $f(I)=ck/2+\sqrt{(ck/2)^2+9k(0.69I)^2}$. Thus $M\le f(I)$ and
$$k(k-1)\le10I+f(I)+30(S-I).$$
If $S\le xk$, convexity in $I$ allows us to test just $0,xk$ with $S=xk$. Both fail since
$$k-1>c+30x,\qquad
(k-1-10x)(k-1-10x-c)>9(0.69x)^2k.$$
Check $(k,c,x)=(364,97,25/4),(358,103,29/5)$, with the second difference increasing in $k$ thereafter. This proves (3).

Let $R$ be the clean interior loss bound above. Since $k/20\le40$, the first price requires
$$0>(a+x-106)k-26a+784-R+67X+260y.$$
At $a=106$ the first three terms are at least 303. At $a=107$ they exceed 363 and increase in $a$ through 112 at $n=470$, exceeding 1000 at 109. For $X=0$ these dominate the respective losses $280,330,520$. For $X>0$ use $X\ge10$ and $R\le820$. This contradiction proves the cap.

## Stronger caps in the upper part of the interval

Apply the following rows in order, still with $n\le573$. In each row the previous cap is $a$, so it suffices to exclude a largest cubic of that size. The last column gives the resulting cap.

| Minimum $n$ | $a$ | Minimum $k$ | $x$ in (3) | Minimum $(a+x-106)k-26a+784$ | Cap |
|---:|---:|---:|---:|---:|---:|
|500|105|395|6.65|285.75|104|
|535|104|431|7.1|278.1|103|
|565|103|462|7.5|185|102|

The same 40 and $a+4$ preliminary comparison gives $X\le65$ since $(a-102)k-66a+784\ge-5552$, so $L\le11$. The two strict polynomial tests for (3) hold at the displayed minimum $k$ with $c=a-9$, and their differences increase thereafter. At $Q=80$ every clean member has $m\ge4$ by coverage. For $X>0$, the previous estimates requiring respectively $j\ge2,1,1$ at minimum $m=4,5,6$ still apply since $k-2X/5\ge369$. The allowance $67X$ plus the fifth column exceeds 820.

For $X=0$ use $A=a$ in (1). In the first two rows use $k\ge395$ and $A\le105$. At minimum $m=4$, $j\le3$ allows at most $309+27=336$ against at least $395-58=337$. At minimum $m=5$, $j\le3$ allows $345,363$ for $m'=5,6$ against $357,367$ respectively. At $m=6$, $j\le2$ allows at most 350 against 377. Thus the loss is at most $\max(9\cdot30,11\cdot20,17\cdot10)=270$.

In the last row $m=4$ is impossible by $4\cdot102+29<462$. At minimum $m=5$, $j\le4$ allows at most $404+18=422$ against $462-38=424$. At $m=6$, $j\le4$ allows 440 against 444. The loss is at most $\max(9\cdot20,10\cdot10)=180$. These losses are strictly below the respective fifth-column margins, completing all three reductions.
