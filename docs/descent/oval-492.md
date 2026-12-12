# An external point cuts the remaining cycle

Research draft for the real orchard problem. Conditional on the geometric and discharging inputs below, the upper bound is
$$t_3(n)\le\lfloor n(n-3)/6\rfloor+1\qquad(n\ge492).$$
Use the [earlier construction and smooth-locus theorem](../derivations.tex) for the other direction and the all-smooth case. This note treats 492 through 573 in one argument. Larger sizes use [the existing chain](README.md). The [529 argument](slope-529.md) remains a separate route above 528 that does not need the new real topology.

## 1. Uniform control of all orbit types

We keep the strips, cuts, notation and joint budgets of [the incidence argument](moment-648.md). For each covered ordered direction choose one actual occurrence. A direction on an integral strip counts in $M_C$ when it is deep and the reverse direction is assigned to the same cubic. The crossing and step comparisons identify a common class, even when the reverse is an endpoint. Class membership includes the additional circular label whenever the circular argument is used.

Suppose an integral strip cubic has an original point outside it. Every class then has a three-colouring of the occurrences, with mutual directions connecting different colours. The original [steps and colours](merging-research.md#steps-and-labels) suffice except for two complete cosets with multiset $P,Q,Q$. For these, [the pencil and determinant proof](oval-review.md) shows that at any $Q$ occurrence the $Q$ partners follow the oval. With a continuous homogeneous lift of the oval, the sign of $\det(q,r,x)$ is constant through that strip, for any fixed exterior original point $x$. It changes under exchanging $q,r$. The two signs and the $P$ colour give three colours. The [second projection argument](torus-sparsity.md) gives a separate check on this geometry.

Two consequences will be used.

1. On restricting the pairs and pivots to any subset of original points, if $v$ distinct pivots use a given class, the deep directions cost at most $2v/3$ per occurrence. Indeed $w$ repeated users leave $v-w$ single users. Their directed count is at most $2(v-w)^2/3$, and adding all pairs at repeated users gives at most $2v(v+w)/3$. The number of occurrences is at least $v+w$. Keep the full original labels and the original exterior point for this restriction.
2. For $a$ original smooth points and $m_C$ occurrences,
$$M_C\le
\begin{cases}
33m_C & a\le60,\\
\frac23(a-45/4)m_C & a\ge61.
\end{cases} \tag{1}$$
For one coset and for several incomplete cosets use [the estimate with repeated arc lengths](repeated-arcs.md), padding the cap to 60 if smaller. It counts each distinct integer in each colour once. The four columns removed at the ends and first-row avoidance ensure the three circular distances are at least $4,5,4$ in deep directions. For three distinct cosets and for two cosets with exactly one complete use [the bound $2a/3-8$](complete-orbits.md), padding to 61 if smaller. For two complete cosets use its [smaller repeated coset argument](complete-orbits.md#the-smaller-repeated-coset) with the new bipartition and $Q\le a/2$ after the same padding. Here the seven forbidden positions persist across all occurrences at a $Q$ user. The padded small prices are $32.5$ and $98/3$, both below 33.

## 2. Bounding cubic occupancy by restricting to exterior pairs

Here is a shorter version of the [exterior argument](cap-below-574.md) for this interval. Assume a violation and set $T=n-4$. We have
$$t+6y+X\le T,\qquad \sum J_p=10B+U\le106n-784-420y-87X.$$
By the [initial caps](descent-376.md) each conic has at most 124 original points and an integral cubic has at most 138, since $139(n+20-139)>106n-784$. Thus the exterior point required in Section 1 exists for every integral cubic. The largest line has size $L\le34$. Suppose the largest original point count of an integral cubic $C$ is $106\le a\le138$ (including any singular point), and put $k=n-a$.

A strip covers at most 137 partners by the [factor test](one-sided-strips.md#a-strip-with-only-four-seed-rows). Every pivot costs at least 40 by $491-3(137-10)=110$. Exterior pivots cost at least $a+b$ and at least $a+3$, using coverage when $b\le2$. At $123\le a\le138$ the resulting $(a+3)(n-a)+40a$ exceeds $106n-784$ by concavity at the endpoints. Hence $a\le122$. Strips now cover at most 124 partners, so the exterior price is at least $a+4$ since $491-3(124-10)=149$. The margin with 40 inside is at least $-4668+87X+420y$ by checking $a=106,122$ at 492. Consequently $X\le53$ and $L\le10$.

### Interior losses

Call a pivot clean if on no line of size at least four. There are $Z_i,Z_o$ unclean pivots inside and outside, with $Z_i+Z_o\le4y+X/2$. Use 80 inside, allowing $40Z_i$ loss. A clean interior member below 80 must have a strip on $C$ since otherwise $a-1\le8b+u$. Reserve one such strip and let $m=b-1\in[3,6]$ so $u\le69-10m$.

Compare the distinct remaining nonlinear factors other than $C$ at two such members. They cover the exterior points except actual omissions and points on lines of size at least six, whose union has size at most $2X/5$. With $j$ distinct shared factors and $A=122$ at $X=0$, $A=124$ otherwise,
$$k-u-u'-2X/5\le j(A-2)+9(m-j)(m'-j).$$
Both pivots are on each shared factor. At $X=0$ no clean pivot has a conic strip. With a fixed member of minimum $m$, any guaranteed $j\ge j_0>0$ bounds the family by $1+\lfloor8m/j_0\rfloor$, since each of its factors has at most eight further intersections with $C$.

| Minimum $m$ | $X=0$ lower overlap | $X=0$ required $j$ | $X>0$ lower overlap (rounded down) | $X>0$ required $j$ |
|---|---:|---:|---:|---:|
| 3 | 292 | 2 | 270 | 2 |
| 4 | 312 | 2 | 290 | 2 |
| 5 | 332 | 2 | 310 | 1 |
| 6 | 352 | 2 | 330 | 1 |

Use $k\ge370$ and $m'=6$ for the upper bounds. With loss at most $70-10m$ per member this gives total clean loss $R\le520$ at $X=0$ and $R\le820$ otherwise. Now for $109\le a\le122$ the margin before $R$ is at least $631+67X+260y$ by using the exterior price $a+4$. Positive $X$ is at least ten. Hence $a\le108$.

### The exterior moment

Restrict to pairs of exterior points, so $k\ge384$. Use $B_e$ exterior strips, $I_e$ integral among them, and $O$ actual omissions from exterior to exterior. Each exterior pivot already spends $a$ on the inside since its $b$ strips cover at most $9b$ interior points. Thus exterior price is at least $ak+B_e+O$.

Define $M_e$ on exterior pairs as above. The crossing proof with two extra slots per occurrence gives
$$k(k-1)\le10I_e+M_e+30(B_e-I_e)+2O+kZ_o.$$
There are eight shallow slots and two endpoint bonuses. Reducible strips with pivot on a conic, or consisting of lines, have at most $2L-8\le12$ deep slots. The remaining reducible directions are at unclean pivots. No singleton discount is used in this restriction.

For each integral cubic $D$ used here, let $d$ count its exterior smooth points. By Section 1 its contribution $M_D$ is at most $2d/3$ per exterior occurrence and at most $d(d-1)$ by single assignment. Weight those $d$ points by $M_D/d$. Cauchy on the $k$ exterior points and Bézout give
$$M_e^2\le k(4I_e^2+99M_e).$$
Set $S=B_e+O+kZ_o/20$. If $S\le6.5k$, then
$$k(k-1)\le10I_e+99k/2+\sqrt{(99k/2)^2+4k I_e^2}+30(6.5k-I_e).$$
The right side is convex on $0\le I_e\le6.5k$. Both endpoints fail since $k-1>99+195$ and $(k-66)(k-165)>169k$ from 384. Thus $S>6.5k$. The loss $kZ_o/20$ fits $40Z_o$. The total margin is strictly above
$$(a+6.5-106)(n-a)-26a+784+67X+260y-R\ge537+67X+260y-R>0.$$
This proves cap **105**.

## 3. Combining the improved price and the diagonal

For integral strip cubics with $61\le a\le105$ original smooth points, use $d=45/4$, $w_C=M_C/(a-d)$, $W=\sum w_C$, $M=\sum M_C$ and $I=\sum m_C$. By (1), $W\le2I/3$ and $4M\le375W$. As in [the shifted diagonal](shift-593.md#the-shifted-moment-and-its-diagonal), $M_C\le a(a-1)-6m_C$ since shallow columns on one support overlap only at endpoints. Hence
$$(a-9)w_C\le\frac{(a-9)(a-1)a}{a-9/4}\le159(a-d)-4670.$$
The second comparison after multiplication by $a-9/4$ is concave from 61 with endpoint differences $715/16,55275/16$. Cauchy now gives
$$\boxed{(M+45W/4)^2\le n(9W^2+159M-4670W).} \tag{2}$$

Use the [two simultaneous prices and crossing count](moment-648.md) with $p=33$ or $48$. The reducible excess over 33 per strip is at most $1640y+333X$:

* For off-conic pivots use $(83/116)573(4y+X/2)\le1640y+205X$.
* Other reducible strips cost extra only at $21\le L\le34$. On intervals $[21,25],[26,28],[29,34]$, the positive excess per strip $2L-41$ is at most $X/33,X/25,X/20$ respectively by comparison with $\binom L2$. In those intervals $B\le5654-8X$ is at most 3974, 3054, 2406 respectively. Thus $128X$ suffices.

The [common price calculation](moment-648.md#4-the-common-reference-price) now yields
$$M\ge H+p(I-B_0)\ge H+p(V-B_0)=g_p(V),\quad V=3W/2,$$
where $B_0=9.95n-75.8$ and $H=n^2-96.1n+668.4$. The deductions at $p=33$ are $1665.9y+349X$ and increase at the other price.

We have $M\le62.5V$ and $g_{33}(2.4n)>150n$, hence $V>2.4n$. For $V\le B_0$ take $p=33$, otherwise take 48. The left side minus the right side of (2) increases in $M$ for $M\ge150n$. Substituting $g_p(V)$ and $W=2V/3$ gives a quadratic concave at price 33 and convex at price 48. It is positive at $V=2.4n,B_0$ and the right derivative is positive at $B_0$. This contradicts (2).

## Formal arithmetic boundary

[The Lean module](../../research/orchard_492.lean) imports the [574 arithmetic](../../research/orchard_descent.lean). Use $Y=20M$, $Z=20I$, and a positive integer $c$ with $z=30cW$ integral. The function 'cleared' at $(n,Yc,z,c)$ is the difference in (2) multiplied by $(120c)^2$. Inputs are 'Accounts' from the earlier module with the new excess coefficients, (2) and the two bounds on $W$. Lean combines the prices, proves the full interval inequalities and invokes the old arithmetic above 573. The reduction from real configurations is a hypothesis of 'conditional_upper_492'. In particular the new real projection argument, local costs, cap proof and incidence lemmas remain manuscript mathematics. [Endpoint tests](check_oval.py) and [their output](oval.log) check the explicit comparisons.

From this directory with Lean 4.36.0 on Linux or WSL, run

~~~sh
lean -R github/research -o orchard_descent.olean ../../research/orchard_descent.lean
LEAN_PATH=. lean orchard_492.lean
~~~

The central comparison at 491 has the opposite sign. This gives neither a counterexample nor a minimality claim.
