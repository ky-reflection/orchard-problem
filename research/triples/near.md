# A small complement by counting two translations together

All bounds here are under a violation at $330\le n\le383$. We use the
[old transverse count](../../docs/descent/transverse-803.md) on the switching strips.
For $b$ strips and $u_p$ omitted partners at a pivot put $J_p=10b+u_p$.
Let $\delta=2[3\mid n]$, $J=106(n-\delta)-784$, $y=t_4$ and
$X=\sum_{i\ge5}\binom i2t_i$. Thus
$$\sum J_p\le J-420y-87X.$$
Use $e_p$ for the number of partners on nontriple lines, so
$\sum e_p\le 2(n-4-\delta)$. We will bound the number of original points
on **any** integral cubic by 135. The checks on integer parameters are in
[check_near.py](check_near.py).

## Notation and the first comparison

For an integral cubic $C$ put $k=|P\setminus C|$, $a=n-k$. Write
$\epsilon\in\{0,1\}$ for the number of singular originals, $A$ for
the smooth originals, $m=a-\epsilon$, $K=k+\epsilon$. The
[small complement lemma](../../docs/descent/descent-376.md#1-count-translations-of-the-holes-as-well-as-the-retained-set)
settles $31K\le 6(n-32)$, including the all-smooth theorem when $K=0$.
Otherwise $k\ge2$ here. An exterior pivot has $J_p\ge a+b$ by Bézout,
and hence $J_p\ge a+1$ also with $b=0$.

The [exterior-pair argument](../../docs/descent/descent-376.md#2-charge-outside-pairs-only-once-across-all-interior-pivots)
gives
$$J\ge(a+1)k+a\min(a-1,k+10)-k(k-1). \tag{1}$$
For $k\le147$, every case left by these tests has $k<80$ and
$a-1\ge k+10$. For smooth $p\in A$ let $d'_p$ count exact triples
through $p$ with both partners off $C$. If a strip uses $C$, reserve
ten there. On each other strip on a different cubic at most eight
exterior partners can have interior mates. This gives
$J_p\ge k+10-2d'_p$ also when no strip uses $C$, by $J_p\ge a-1$ then.
The singular original cannot use a strip on $C$ by Bézout on a central
triple, so it always pays at least $a-1$. Hence
$$\sum_{p\in A}d'_p\ge T=
\max\left(0,\left\lceil\frac{(a+1)k+a(k+10)+\epsilon(a-11-k)-J}{2}
\right\rceil\right).$$

## Closing the low-loss translations

Write $\kappa$ for the collinear sum in the smooth group. Put
$d_p=|\{b\in A:\kappa-p-b\notin A\}|$. A failure with a distinct
partner on an exact triple requires an off-curve point, distinct for
each such partner. It cannot use either of the two off-curve partners
on a triple counted by $d'_p$. A singular original has at least
$m-k$ nontriple partners since it cannot form a triple with two smooth
points. Consequently
$$
d_p\le k+1+e_p-2d'_p,\quad
\sum_A e_p\le E=2(n-4-\delta)-\epsilon(m-k),\quad
\sum_A d_p\le D=m(k+1)+E-2T.
$$

Define $\lambda_g=|(A+g)\setminus A|$. Each arrow $b\to b+g$ within
$A$ gives $\lambda_g\le d_b+d_{b+g}$ by comparing the two reflected
translates of $A$ with $A$ itself. Therefore
$$(m-\lambda_g)(\lambda_g-2k-2)\le 2E.$$
The excluded integer interval is $[M+1,m-L-1]$, nonempty in all the
remaining cases. Write $H=\{g:\lambda_g\le M\}$. It is finite since
each such $g$ is a difference of two elements of $A$.

If $g,h\in H$ but $g+h\notin H$, subadditivity forces both losses
into $[j,M]$, $j=m-L-M$. Compare simultaneously the directed arrows for
$g$ and for $h$. The heads of the first and tails of the second overlap
in at most $L$ points, since each overlap gives a different arrow for
$g+h$. The other pairing of heads and tails has the same bound. In
each pairing the total endpoint cost is at most $D+L(k+1)+E$, counting
one copy of the overlap twice. We obtain
$$
2\min(j(m-j),M(m-M))
 \le\sum_{v=g,h}\lambda_v(m-\lambda_v)\le2D+2L(k+1)+2E. \tag{2}
$$
The two summands count the two lists even if the increments agree.
When $j\le M$ the left side exceeds the right by at least 652 by
the integer check. Thus $H$ is closed, and symmetry makes it a subgroup.

Choose $p$ with $d_p\le d=\lfloor D/m\rfloor$. Write $B=A\cap(p+H)$,
$u=|B|$, $s=m-u$. Every outlier $b\in A\setminus B$ satisfies
$m-L\le d_b+d_p$, hence
$$s\le s_0=\lfloor E/(m-L-d-k-1)\rfloor.$$
We check positivity of the denominator, $2s_0<m$ and
$(m-s_0)(m-2s_0)>D$. Thus $\kappa-3p\in H$, since otherwise pairs in
$B$ alone give at least $u(u-s)$ failures. The coset is closed under
completion.

## Ruling out a large number of holes

Write $r$ for the number of holes $R=(p+H)\setminus B$. Let $D_V$ count
ordered pairs in $V$ completing outside $V$, including diagonal pairs.
As in the small complement lemma, the two kinds of cross pairs give
$$D_B\le D-2s(u-s)=D_0.$$
For $g\in H$ the common translation loss $\mu_g$ of $B$ and $R$ is
at most $M$, by restriction to this coset, and $\sum_H\mu_g=ur$.
Apply the arrow inequality first to **the retained points**. It gives
$$2uD_B\ge\sum_H\mu_g(u-\mu_g)\ge(u-M)ur.$$
We check $2D_0<u(u-M)$, with minimum slack 182. Thus $r<u$, including
when $M$ is too large for an average-loss argument alone.

The [translation estimate](../../docs/descent/descent-376.md#a-translation-estimate-using-symmetry)
on the original $A$ gives an additional upper bound
$$M_*=\max\{i\in\mathbb Z:0\le i\le M,\quad i(m-i)\le D\}.$$
Every translation in $H$ has loss at most $M_*$, so
$ur\le(u+r)M_*$ by summing the restricted losses in the coset.
Expansion of complements gives $D_B=r(u-r)+r^2-D_R=ur-D_R$,
where $D_R$ counts failures on $R$. In particular use only
$$r(u-r)\le D_0,\qquad ur\le(u+r)M_*.$$
For every remaining $r$, with $\ell=K+s$, the lower bound from
[deletion and reinsertion](../../docs/descent/descent-376.md#reinsert-only-the-genuine-external-points-at-full-price)
on six times the formula minus the triple count is
$$(2\ell+r)u-2\ell^2-r^2-6Kr-36K-12r-4\ge5270.$$
This is the last contradiction for $k\le147$.

## The complementary range

Suppose $a\ge136$, $k\ge148$. Every interior pivot pays at least 20.
A single strip on $C$ omits all exterior partners, and the other cases
follow from the number of strips or from Bézout on $C$. Therefore
$$(a+1)k+20a+87X\le J,$$
so $X\le55$. Use the [shared factor test](../../docs/descent/cap-below-574.md#interior-pivots-and-shared-factors)
at an interior price $Q=50$, then $Q=60$. An interior pivot lying on a
line of size four or more may lose $Q-20$ each time the comparison is
made. Their number is at most $4y+X/2$. Each comparison starts afresh.

Each other interior pivot paying below $Q$ uses $C$ and has
$1\le b-1=h\le H=Q/10-2$, with $u_p\le Q-11-10h$.
Keep its nonlinear factors other than $C$. These all pass through
the pivot by the [clean strip test](../../docs/descent/one-sided-strips.md#a-strip-with-only-four-seed-rows).
They cover the exterior except for omissions and points on lines of
size at least six, numbering at most $2X/5$ in total for those lines.
Fix a pivot with minimum $h$. The test
$$k-2(Q-11-10h)-2X/5>9hH$$
forces any other such pivot to share a factor with it. Thus at most
$1+8h$ pivots have a loss. If there are none the same upper bound on
the loss is automatic. The maximum of
$(1+8h)(Q-10-10h)$ is 340 or 510, respectively, denoted by $Z$.
We must have
$$(a+1)k+Qa-Z-J+(87-(Q-20)/2)X\le0.$$
The first test implies $k\ge171$ and $X\le16$, enough for the second
overlap check. At 60 the constant term is at least 63, a contradiction.

## Conics and the second largest

The [conic calculation](../../docs/descent/descent-376.md#3-conics) applies unchanged.
To start it, the rough conic bound $n/2+4$, line size at most 28,
and cubic cap 135 already imply at least 20 per pivot. Both endpoint
polynomials are positive here. Thus each irreducible conic has at most
124 originals. By the factor tests each strip has at most 134 partners.
This gives at least 30 per pivot, and at least $a+2$ on the exterior of
a cubic with $a\le135$ originals. In the latter claim use coverage if
$b\le1$ and Bézout otherwise.

Now count only smooth originals. For a cubic with $A$ of them and a
second with $a'$ of them, $109\le A\le135$, the same exterior bound
holds outside the respective smooth sets. A singular pivot cannot use
the cubic in question. At most nine of the $A$ can lie on the second.
When $a'+2\ge30$ we get
$$(A+2)(n-A)+(a'+2)(A-9)+270\le J.$$
For the sizes relevant below, $a'\ge43$, this implies
$$a'\le\left\lfloor
\frac{106N-784-(A+2)(N-A)-270}{A-9}\right\rfloor-2,\qquad N=\max(n,331).$$
The right side decreases weakly with $N$. At 330 the change is covered
by the divisibility saving in $J$.
