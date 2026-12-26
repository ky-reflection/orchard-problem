# A cubic with at most a quarter as many outsiders

**Claim.** Let $m$ of $n\ge57$ distinct real projective points lie in the smooth
locus of a geometrically irreducible cubic, and let $k=n-m$. If $m\ge4k+13$, then
$$
 t_3\le \lfloor n(n-3)/6\rfloor+1 .
$$
Take all the smooth originals when applying the proof. A singular point counts as an
outsider. There is no restriction on long lines.

This variant of [the quarter argument](../quarter.md) uses the
[restoration idea](../augmented.md) twice in the *same* count.
A completed pair becomes part of a four-point line and also removes a candidate
ordinary line. A second moment then leaves at most six holes. The proof is
independent of the local certificate and the real-pencil estimates used at 61.

## 1. Large differences

Suppose $6t_3>n(n-3)+6$. Write $T=\binom n2-3t_3\le n-4$ for the number of
pairs on lines of size different from three. Call them bad pairs.
We have $m\ge49$. Use the [smooth cubic group law](../cubic.md) with
collinearity sum $\kappa$. For the $m$ smooth originals $A$ set
$$
 D_0=\#\{(x,z)\in A^2:\ \kappa-x-z\notin A\},
 \qquad \xi_A(\eta)=|A\cap(A-\eta)|.
$$
An outsider completes at most $\lfloor m/2\rfloor$ disjoint pairs to exact
triples. Each exact triple inside $A$ contributes six successful ordered pairs.
With $\sigma=m\bmod 2$ this gives
$$
 D_0\le m^2-2\left(\binom m2-T-k\lfloor m/2\rfloor\right)
 \le(k+3)m+(2-\sigma)k-8\le(m^2-45)/4,
$$
using $4k\le m-14+\sigma$.

Write $\xi=\xi_A(\eta)$. The two rectangle bounds are
$$
 \xi(m-\xi)\le D_0,\qquad \xi(m-2k-2-\xi)\le2T.
$$
Indeed set $P=A\cap(A-\eta)$. For $(x,z)\in P\times(A\setminus P)$ put
$w=\kappa-x-\eta-z$. If $w\in A$, record $(x,w)$, which misses $z+\eta$.
Otherwise record $(z,x+\eta)$. Both maps are injective and the first coordinates
separate the images. In the first image fix the first coordinate and in the
second fix the second. At most $k+1$ entries per such row or column are diagonal
or completed by outsiders. The rest are directed bad pairs.

Hence $|m-2\xi|\ge7$. At both ends of $[5,(m-7)/2]$ the second left side
exceeds $2T$, since it is $5(m-2k-7)$ and $(m-7)(m-4k+3)/4$, respectively.
The large differences, with at least $(m+7)/2$ representations, form a finite
subgroup $H$. Subtracting two of them gives at least seven representations by
aligning a common endpoint, so the difference is again large.

Let $A_0$ consist of the points of $A$ with at most ten bad neighbours.
At most $2T/11$ points of $A$ are omitted. Reflection $z\mapsto\kappa-x-z$
at $x\in A_0$ loses at most $k+11$ points of $A$. Thus any two such
reflections give a translation with at least $m-2k-22>4$ representations.
Translate so $A_0\subset H$. Through a fixed point of $A_0$ at least
$m-k-11-4T/11>0$ partners give exact triples in $A_0$, so also $\kappa\in H$.

Set $V=A\cap H$, $u=|V|$, $y=m-u$. An outlier in $A\setminus V$ has at
most $k+y-1$ partners in $V$ giving exact triples, since the third point
has to be outside $V$. Hence
$$
 y(m-2y-k+1)\le T,\qquad y\le 2T/11 .
$$
On $[2,2T/11]$ both endpoint values exceed $T$ by $k\le(m-13)/4$ and $m\ge49$.
Thus $y\le1$. Put $\ell=n-u$. We have
$$
 u\ge48,\qquad \ell\le u/4-2,\qquad T\le5u/4-6,\qquad
 \xi_V(\eta)\ge(u+6)/2\quad(\eta\in H).
$$
The last bound loses at most the one outlier, since a representation of a
difference in $H$ has both ends in the same coset.

## 2. Restoration and the second moment

Write $h=|H|$, $r=h-u$, and let $I$ count original bad pairs inside $V$.
Let $D$ count ordered pairs of $V$ missing their third root in $V$.
For each hole that root occurs at least $u-r$ times. Let $M$ count original
exact triples with two distinct points of $V$ whose third root is a hole. Then
$$
 r(u-r)\le D\le 2M+2I+u .
$$
Restore all $r$ holes. Each of the $M$ lines now has exactly four points.
By Melchior, the number of ordinary lines in the enlarged set satisfies
$$
 3+M\le t'_2\le h+r\ell-M+T-I .
$$
Indeed, internal ordinary lines of $H$ are tangents. Each of the $M$ lines
uses a distinct hole–outsider pair. The remaining ordinary lines were ordinary
before and were not internal to $V$. Combining,
$$
 D\le r\ell+h+T+I+u-3\le (u/4-1)r+9u/2-15 . \tag{1}
$$
For $7\le r\le3u/5$, the two endpoint values of $r(3u/4+1-r)$ both
exceed $9u/2-15$.

If $\theta=r/u>3/5$, put $d=D/(ur)<1/4+13/(2u)$ by (1).
Let $\psi(z)$ count ordered pairs in $V$ summing to $\kappa-z$.
Count equal sums as equal differences. Cauchy on $V$ and on the holes, then
$(u-\xi_V)(\xi_V-\alpha u)\ge0$ with $\alpha=1/2+3/u$, give
$$
 \frac{(u^2-D)^2}{u}+\frac{D^2}{r}
 \le\sum_{z\in H}\psi(z)^2=\sum_{\eta\in H}\xi_V(\eta)^2
 \le (1-\alpha\theta)u^3 .
$$
Consequently
$$
 \tfrac12+3/u\le 2d-(1+\theta)d^2
 \le 2d-\tfrac85d^2
 \le \tfrac25+\tfrac65(d-\tfrac14)<\tfrac25+\tfrac{39}{5u}.
$$
The tangent at $1/4$ in the penultimate step gives a contradiction even at
$u=48$. Thus **$r\le6$**.

## 3. Tangents suffice

There are at least $u-3-4r$ distinct tangent pairs in $V$. Indeed
$\kappa-2x=x$ has at most three real solutions and each hole has at most
four preimages under $x\mapsto\kappa-2x$. A line cannot be tangent at two
different points. If $\ell=0$, these pairs and at least $(u-r-4)/2$
more per hole are bad, so $T\ge n-3$.

For $\ell>0$ each outsider to $V$ completes at most $r+6$ pairs of $V$.
There is one possible line per hole, and at most six smooth contacts by the
polar conic. A singular point or a smooth outlier completes none. Indeed, in
the latter case the residual point belongs to $H$ by the group law.
Subtract the tangent pairs and the pairs missing at holes when counting
internal triples, then add triples with one outsider and those with at least two, in that order.
$$
\begin{aligned}
6t_3 &\le 2\left(\binom u2-(u-3-4r)-r(u-r-4)/2\right)
          +6\ell(r+6)+6\binom\ell2 \\
 &\le u(u-3)+6+72\ell+3\ell(\ell-1) .
\end{aligned}
$$
Here $r(u-r-4)\ge8r$ and $r+6\le12$. The right side is at most
$n(n-3)+6$ since their difference in the required direction is
$2\ell(u-\ell-36)\ge0$. This proves the claim.

In particular at $n=57,58,59$ a violation would require $m\le48,48,49$
respectively. This alone makes no assertion about smaller cubic populations.
