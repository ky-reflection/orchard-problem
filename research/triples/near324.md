# Refining the complement estimate for 324–329

Use the [330 cap proof](near.md) with the following changes. All
cardinality tests below are in [check_324_cap.py](check_324_cap.py).
They use $J=106(n-\delta)-784$ before the deductions for $X,y$.

## Exterior chords at both ends

Let $t$ be the number of triples through a smooth interior point and two
off-curve points. At an exterior pivot let $c$ count incidences with
such triples, and $u_o$ its omitted exterior partners. Each strip
meeting the original cubic in at most nine points can cover at most nine
of the exterior partners in these triples since their mates are interior.
Thus $9b+u_o\ge c$, and counting all interior partners gives
$J_p\ge a+b+u_o\ge a+c/9$. The exterior total is at least $ak+2t/9$.
When the first comparison is used with a possible singular original,
apply the same reasoning to **all** interior-exterior-exterior triples,
including those through a singular point. We get
$$9J\ge9a(k+\min(a-1,k+10))-8k(k-1).$$
When this comparison does not exclude $k\le147$ and the original coset
lemma does not apply, $k<80$. For the remaining comparison use only the
smooth $t$ and retain the singular payment $a-1$ in full. Replace the
earlier $T$ by
$$T=\max\left(0,\left\lceil
9\{a(2k+10)+\epsilon(a-11-k)-J\}/16\right\rceil\right).$$

## Two simultaneous losses and additive energy

In (2) of the preceding proof the two losses in $[j,M]$ have sum at
least $m-L=j+M$. The minimum of the sum of their two concave quadratics
occurs at a vertex of that triangle. As
$M(m-M)-j(m-j)=(M-j)L\ge0$, use the lower bound
$$M(m-M)+j(m-j).$$
It exceeds the same upper bound by at least 426 when this check is needed.

With the notation $u,r,D_B,D_0$ for the coset and its holes, let
$\mathcal E$ be the number of ordered quadruples of $B$ with equal
pair sums. Rearranging as differences and using the translation losses
gives
$$\mathcal E=\sum_g(u-\mu_g)^2\le u^3-(u-M)ur.$$
Counting sums with completion in $B$ gives the lower bound
$(u^2-D_B)^2/u$. Thus
$$(u-M)ur\le 2uD_0-D_0^2/u,$$
using $D_B\le D_0<u^2$. The check excludes $r\ge u$.
When $r>0$ also include the sums completed by holes, adding
$D_B^2/r$ to the lower bound. Provided $(u+r)D_0\le u^2r$, the
resulting lower bound is decreasing up to $D_0$, giving
$$u^2r^2(u-M)\le 2ru^2D_0-(u+r)D_0^2.$$
Use it together with $r(u-r)\le D_0$ and $ur\le(u+r)M_*$ from the
[corrected complement argument](near.md#ruling-out-a-large-number-of-holes) before reinsertion.
The least reinsertion margin is 4062.

## Getting the cap down to 130

For $k\ge148$, $a\ge138$, repeat the comparisons at 20, 50 and 60
using $X\le65$ before the first overlap and $k\ge171,\ X\le21$ when
the second is needed. The final margin is at least 97. Thus the first
cap is 137. The conic calculation still gives 124, line sizes are at
most 26, and a strip has at most 136 partners. The price is at least
30 at each pivot and at least $a+2$ at exterior pivots as before.

Suppose now $131\le a\le137$, on the whole cubic. Here $k\ge187$.
Use the price 60 again with the new exterior price. First the price
20 gives $X\le62$, then the same price 50 argument at $k\ge187$ gives
$X\le25$. This suffices for all four overlap tests at price 60,
including $187-18-10>144$ at $m=4$. The necessary comparison is
$$(a+2)k+60a-510+67X\le J.$$
This excludes $X\ge10$, so $X=0$. All other integral cubics have at
most 60 original points by the second-largest argument applied to
whole sets. Each strip at a clean exterior pivot consequently covers
at most 59 partners. A reducible strip at a clean pivot would need a
line of size at least six. For $b\le3$ use $n-1-3(59-10)\ge a+4$,
and otherwise use Bézout. Thus the clean exterior price is at least
$a+4$.

For clean interior pivots below 60 the residual count $m$ is at least
three by $k>2\cdot59+29$. If the minimum is three the omissions are at
least $k-3\cdot59\ge10$, so no clean loss exceeds ten in that case
either. The pair comparisons $k-38>9\cdot3\cdot4$ and $k-18>9\cdot4^2$
give at most 33 members, hence total loss at most 330. All unclean
losses fit in $420y$, since each of at most $4y$ pivots loses at
most 30. But $(a+4)k+60a-330>J$. Therefore $a\le130$.
