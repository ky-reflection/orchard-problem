# A common starting bound down to 376

Research draft, 12 December 2026. This is an intermediate reduction for the descent plan, not a proof of the formula at 376. Two parts can be used independently.

* A violation of the real orchard formula cannot have just $k\ge1$ points outside the smooth locus of an integral cubic if $n\ge 31k/6+32$.
* Using the unweighted strip estimate from [803](transverse-803.md), for every $n\ge376$ a violation has at most 189 points on any integral cubic and at most 124 on any irreducible conic. Below, a smaller cubic cap is given directly as a function of $n$.

Write $F(n)=\lfloor n(n-3)/6\rfloor+1$. All estimates below assume $L_3(P)\ge F(n)+1$. The conclusions concern original points, before removing any points on rich lines. The [reference derivations](../derivations.tex) supply the real cubic group law, coset formula, polar bound and the all-smooth case.

## A translation estimate using symmetry

For a finite set $A$ of size $m$ in an abelian group let
$F(S,T)$ count pairs $(x,y)\in S\times T$ with
$\kappa-x-y\notin A$, where $S,T\subseteq A$.
Put $D=F(A,A)$ and $d_x=F(\{x\},A)$. For a translation $g$ set
$B=\{x\in A:x+g\in A\}$, $C=B+g$ and $\lambda=m-|B|$.
Then
$$
\boxed{\lambda(m-\lambda)\le F(B,A)+F(A,C)-F(B,C)\le D.}
$$

Indeed $R_x=\kappa-x-A$ satisfies $|A\setminus R_x|=d_x$ and
$R_x\cap R_{x+g}=\kappa-x-C$. Hence for an arrow $x\to x+g$
inside $A$ the exact identity is
$$
d_x+d_{x+g}=\lambda+F(\{x\},C)+|A\setminus(R_x\cup R_{x+g})|.
$$
Sum over $B$, using symmetry for the second term on the left.
The difference of the three counts in the box is exactly the number
of failures in $(B\times A)\cup(A\times C)$. This works with diagonal
pairs, including in groups with two-torsion. In the orchard application
if each row contains at most $k+1$ failures other than the nontriple
directions, the same holds for each column. If the number of those
nontriple directions is at most $E$, the union therefore also gives
$ (m-\lambda)(\lambda-2k-2)\le E. $

## 1. Count translations of the holes as well as the retained set

Let $A$ be the $m=n-k$ original points on the smooth locus. A singular point in the configuration belongs to the $k$ others. In the group law put
$$d_a=|\{b\in A:-a-b\notin A\}|,\quad D=\sum_{a\in A}d_a,\quad
\lambda(g)=|(A+g)\setminus A|.$$
If $e_p$ is the number of nontriple partners of $p$, then $\sum e_p\le2(n-4)$ and $d_a\le k+1+e_a$. A failed completion with distinct entries on a three-point line uses a different exterior point for each partner of $a$. Thus
$$D\le m(k+3)+2k-8.$$
For all $g$, the $m-\lambda$ pairs of difference $g$ each give $\lambda\le d_a+d_b$ by the triangle inequality for translates. Consequently
$$(m-\lambda)(\lambda-2k-2)\le4(n-4).$$
For $m\ge25k/6+32$ this excludes $2k+12\le\lambda\le m-10$ by concavity, since $10(m-2k-12)>4(n-4)$. Put $J_0=2k+11$. The translations of loss at most $J_0$ form a finite subgroup $H$, since $2J_0<m-9$ and they are all differences in $A$.

Choose $a\in A$ with $d_a\le k+3$ by averaging. Write $C=a+H$, $B=A\cap C$, $u=|B|$, $s=m-u$. Every $b\in A\setminus C$ has $d_b\ge m-9-d_a$ and hence $e_b\ge m-2k-13$. Since $5(m-2k-13)>2(n-4)$ we have $s\le4$. If $3a\notin H$, pairs of $B$ complete outside $C$, giving $D\ge u(u-s)\ge(m-4)(m-8)>m(k+3)+2k-8$. Thus $C$ is closed under completion.

Write $R=C\setminus B$, $r=|R|$, and for $U=B,R$ let $D_U$ count ordered pairs of $U$ completing outside $U$, including diagonal pairs. All failures within $B$ miss $A$, and the two directions of the cross pairs between $B$ and $A\setminus C$ cost at least $2s(u-s)$ further failures. With $t=k+4$,
$$D_B\le D-2s(u-s)\le u(k+3)+2k-8+s(k+3-2u+2s)<ut.$$
Also $u\ge25t/6+11$, so $D_B<u^2/4$.

Here is the useful complementary calculation. For $g\in H$ the losses of $B$ and $R$ are identical, say $\mu(g)$, since translation permutes $C$. Moreover $\mu(g)\le J_0$ by restriction to this coset. Summing over $H$ gives $\sum\mu=ur$ and hence $ur/(u+r)\le J_0<u/2$, so $r<u$.

For each hole $z$ the number of representations $\kappa-z=b+b'$ in
$B$ is $u-r$ plus the number of representations $\kappa-z=c+c'$ in
$R$. Summing the latter counts **successful** pairs of holes. Thus
$$D_B=r(u-r)+(r^2-D_R)=ur-D_R\ge r(u-r).$$
This corrects the sign in the previous draft. A lower bound on $D_R$
cannot be used as a lower bound on $D_B$.

Here is a way to exclude the large root using only the displayed
lower bound and Cauchy's inequality. By the
[translation estimate](#a-translation-estimate-using-symmetry),
$\lambda(m-\lambda)\le D\le m(k+4)\le 6m^2/25$.
In $H$ we have $\lambda<m/2$, hence $\mu\le\lambda\le 2m/5\le9u/20$
since $m\ge37$ and $u\ge m-4$. Suppose $r\ge u/2$. Put
$z=r/u$ and $b=D_B/u^2$. Then $z(1-z)\le b<6/25$ gives $z>3/5$.

Count ordered quadruples in $B$ with equal pair sums.
By differences the count is $\sum_{g\in H}(u-\mu_g)^2$, at most
$u^3-(11u/20)ur$ since $\sum\mu_g=ur$ and
$\sum(u-\mu_g)=u^2$. By sums, Cauchy on the completions in $B$ and
in $R$ gives at least $(u^2-D_B)^2/u+D_B^2/r$. Consequently
$$\frac{11z}{20}\le 2b-(1+1/z)b^2
   \le \frac{12}{25}-(1+1/z)\frac{36}{625}.$$
The second inequality uses $b\le6/25<z/(1+z)$.
At $z=3/5$ the left side already exceeds the right by $9/2500$.
Its slope is $11/20$, while the slope on the right is at most
$4/25$. This excludes $r\ge u/2$.

For $0\le r<u/2$ the quadratic is increasing and
$$(5t/3)(u-5t/3)\ge ut.$$
Hence $r<5t/3$. The estimate for the holes uses no enumeration and no structural classification of finite subgroups.

### Reinsert only the genuine external points at full price

Put $\ell=k+s$. Deleting the $r$ holes from the closed coset costs at least $r(u-5)/2$ triples, by the ordinary degree bound five in the full coset and subtracting at most one overlap per pair of holes. A triple with two points of $B$ cannot be completed by a point of $A\setminus C$. Each of the $k$ others supplies at most six tangents by the polar conic and at most one chord through each hole. If the other point is singular it cannot be on a line with two smooth cubic points by Bézout. Any remaining new triple uses a pair of the $\ell$ inserted points. Thus
$$L_3(P)\le F(u+r)-r(u-5)/2+k(6+r)+\binom\ell2.$$
Accounting for the two floor remainders, six times $F(n)-L_3(P)$ is at least
$$(2\ell+r)u-2\ell^2-r^2-6kr-36k-12r-4.$$
It is increasing in $\ell$ over $[k,k+4]$. Substitute $\ell=k$, $u=25t/6+11$ and minimize in $0\le r\le5t/3$ at the endpoints by concavity. The two values are
$$19t^2/3-94t/3+20,\qquad t^2/2+7t+20.$$
Both are positive for $t\ge5$. This proves the first claim. The $k=0$ case at the scales used below is the reference on-cubic theorem.

## 2. Charge outside pairs only once across all interior pivots

Now use the one-sided switching strips and only their first bound
$$\sum J\le106n-784-87X-420y,\qquad J=10b+u_p.$$
Here $u_p$ denotes actual uncovered partners, $y=t_4$ and $X=\sum_{i\ge5}\binom i2t_i$. The pencil estimate $5(n-1-2j)\le n-4$ supplies at least fifteen vertices per support from $n=36$, so the local geometric assumptions on support length hold throughout this section.

Fix an integral cubic with $a$ original points and write $k=n-a$ **now counting only points off the curve**. For an exterior pivot every strip cubic meets it in at most nine points, so the total exterior charge is at least $ak$. For each interior pivot $p$ let $d_p$ count three-point lines through it with two exterior partners. Crucially
$$\sum_{p\text{ interior}}d_p\le\binom k2.$$
This is a budget for the entire family of covers. The line of an exterior pair can contribute to at most one interior pivot, regardless of how often a strip endpoint is repeated.

If any strip at $p$ is supported by the given cubic, reserve ten for one such strip. Each other strip on a different cubic meets the given one in at most eight points besides $p$. Thus it covers at most eight exterior partners whose mate is interior. Strips on the original cubic cover none of these. Exterior partners on exterior-exterior triples cost at most $2d_p$ exceptions and all remaining uncovered partners are charged in $J$. We obtain $J_p\ge10+k-2d_p$. If no strip uses the given cubic then $J_p\ge a-1$ by counting its other original points. In either case
$$J_p\ge\min(a-1,10+k)-2d_p.$$
Therefore
$$\boxed{\sum J\ge ak+a\min(a-1,k+10)-k(k-1).}$$
For $a\ge21$ and $k\ge10$ we also have $\sum J\ge a(k+20)$. An interior pivot either pays for two strips or has at least ten omissions if its only strip is the given cubic. The no-strip and different-strip cases are immediate.

### A uniform cap

For $n\ge376$ consider $a\ge21$. The first result, allowing one singular point, requires $k>k_0=6(n-32)/31-1$. Up to $k=n/2-6$ use
$$(n-k)(2k+10)-k(k-1)>106n-784.$$
By concavity in $k$ it suffices to check $k_0,n/2-6$. Writing $z=n-376$, the two differences are
$$(264z^2+98800z+491990)/961,\qquad z^2/4+187z/2+542.$$
So $a<n/2+6$. The second bound implies $a(n+20-a)\le106n-784$. This quadratic is increasing for $a\le n/2+6$, and at $a=n/2+6$ the difference is $z^2/4+92z+116$. Hence an initial cap on **all** integral cubics is
$$A_3(n)=\left\lfloor\frac{n+20-\sqrt{(n+20)^2-4(106n-784)}}2\right\rfloor.$$
It exceeds 20 and is below 190, since the difference at $a=190$ is $84z+68$ and $190<n/2+6$.

## 3. Conics

Every pivot now costs at least twenty. A single strip with fewer than ten omissions would put at least $n-9$ points on one cubic. Integral cubics are handled above. For conics the pair count gives $a(a-1)\le a(n-a)+2n$ and hence $a\le n/2+4$. A line has at most $1+\sqrt{2n}$ points. The bounds for a conic and line or three lines are below $n-9$ from 376. This also handles degenerate cubic factors.

For an irreducible conic with $a\ge125$ original points use [the exterior and interior conic tests](barrier-threshold-1148.md#starting-component-cap), with this minimum of twenty:
$$20n+(n-4y-X/2-a)(a-20)+a(a-21-2X/5)_+\le106n-784-87X-420y.$$
The smallest difference occurs at $y=(n-X)/7$ by Euler and the pair budget, as the coefficient of $y$ is $500-4a$. Seven times the difference becomes
$$-7a^2+3an+aX/2+140a-242n+179X+5488+7a(a-21-2X/5)_+.$$
The slopes on the two sides of the breakpoint give the minimum at $X=\min(n,5(a-21)/2)$. Up to $a_0=21+2n/5$ this gives a concave quadratic in $a$, and above $a_0$ the slope is $7n/10-7>0$. At $125,a_0$ the two values are
$$133n-23597,\qquad 7n^2/25-511n/10+5341,$$
both positive. This proves the cap 124. One can start the existing component iteration at $\max(124,A_3(n))$. Its guard for truncated increments must still be checked, or the truncated comparison used directly.
