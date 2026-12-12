# A boundary count and a conditional descent to 330

For the real orchard problem, let $F(n)=\lfloor n(n-3)/6\rfloor+1$.
Conditional on the geometric reductions, the upper bound $t_3(n)\le F(n)$
now holds for **all $n\ge330$**. This manuscript treats $330\le n\le383$.
Use [the whole-triple comparison](threshold-384.md) for 384–573 and
[the archived argument](../../docs/descent/README.md) from 574.
The [reference manuscript](../../docs/derivations.tex) gives the
matching construction and the full smooth-cubic bound.

## The inputs

Suppose a violation exists. As usual $t_2+6t_4+X\le n-4-\delta$,
where $X=\sum_{i\ge5}\binom i2t_i$ and $\delta=2[3\mid n]$.
We use the following results on original points and actual occurrences.

* [Two translations and the component caps](near.md) give at most
  135 original points on any integral cubic and 124 on any irreducible
  conic. The largest two integral cubics satisfy the further inequality
  there. The pencil bound supplies at least fifteen vertices on every
  support, as in [the starting comparison](../../docs/descent/descent-376.md).
* [Boundary accounting](ends.md) gives, for the prices $p$ allowed in
  its table, the lower bound
  $$\sum_C(M_C-pm_C)_+\ge H(N)-pB(N),\qquad
  H(N)=N^2-80N+550,\quad B(N)=19N/2-71,\quad N=\max(331,n).$$
  At $330$ use the extra $2(79+19p/2)$ in (3) there. The extra exceeds
  the required increase from 330 to 331 for $p\ge18$.
* $M_C$ counts the outgoing directions from deep pivots at triples
  assigned wholly to $C$. Use the
  [extended label bounds](labels.md#extension-for-the-new-boundary-account)
  and the [shallow diagonal](whole.md#the-diagonal-available-on-each-cubic)
  on this same statistic. We count $a$ smooth original points per
  curve. Any such curve has an exterior original point.

## Excess on one curve

Let $k=\max(18,293a/500-67/10)$. If $k\le p$ put $E_p(a)=0$.
Otherwise $a\ge43$ and the diagonal with $2v\ge54$ gives
$M_C+6m_C\le A=a^2-3a-48$ whenever $M_C>pm_C$. The maximum possible
excess over the two lines $(k-p)m$ and $A-(p+6)m$, taking the lesser
at each $m$, is $E_p(a)=A(k-p)/(k+6)$.
On the following ranges insert a third line $(k-p-h)m+hL$.

| $a$ | $h$ | $L$ |
|---|---:|---:|
|49–54|$5/2$|$1.14a$|
|55–65|$3$|$1.17a$|
|66–74|$3$|$1.20a$|

Here $m_2=(A-hL)/(k+6-h)\ge L$ and we replace the formula by
$$E_p(a)=\max((k-p)L,(k-p-h)m_2+hL).$$
This follows by the two breakpoints of the lower envelope.

## Keeping the largest curve in the intersection inequality

For the distinct integral strip cubics with $a\ge43$, use the
[weighted intersection proof](threshold-384.md#a-scalar-dual-of-the-weighted-intersection-bound)
at the unique nonnegative rational solution of
$t=9\sum_C(a_C-t)_+/(a_C-9)$. Then
$$\sum_C\frac{(a_C-t)_+^2}{a_C-9}\le N-t^2/9,\qquad 0\le t\le3\sqrt N.$$

If all sizes are at most 108 take $u=v=R=0$ and $c=9$, $d=0$.
Otherwise take one largest size $A_*$ and the tabulated range
$109\le u\le A_*\le v\le135$. The table uses $R\ge E_p(A_*)$ and
an upper bound on every other size from the second-largest comparison.
Since $t<109$, the term $(A_*-t)^2/(A_*-9)$ is increasing in $A_*$
on this range. Remove that one curve, taking $c=9(u-9)/u$, $d=9$.
The remaining intersection budget is at most
$$N-t^2/9-(u-t)^2/(u-9)=N-u-(t-d)^2/c.$$
Thus in both cases the remaining curves have total excess at least
$G(N)=H(N)-pB(N)-R$ and total intersection weight at most
$W(N,t)=N-u-(t-d)^2/c$.

## Closed intervals and the certificate

The [135 rows](bands330.csv) cover $331\le N\le383$, the two cases
of the largest size, and the full interval
$0\le t\le d+\sqrt{c(N-u)}$. The two columns for $t$ are multiplied
by 100 and the price by 20. The [rational verifier](check_330.py)
checks all coverage and reserve inequalities. For a row with reference
$N_0$, $l\le t\le r$, and $D_a=(a-9)E_p(a)>0$ in its allowed range, it
verifies $G(N_0),G'(N_0)>0$, $a>r$, $G'(N_0)(a-r)^2\ge D_a$ and
$$G(N_0)(a-t)^2>D_a W(N_0,t). \tag{4}$$
For (4) minimize at $t-d=G(N_0)(a-d)/(G(N_0)+D_a/c)$ clipped to the
interval. Expansion in $N-N_0$ gives the same strict inequality at $N$.
There are 4,223 positive comparisons. The least quadratic value is
$736331411/1125000000$ at $N_0=331$, $u=117$, $v=120$, $a=52$,
$p=116/5$ and $t=49.93$.

There is at least one positive remaining term since $G(N)>0$.
Then $a>t$ forces $W(N,t)>0$. Multiplying (4) at $N$ by
$1/((a-9)W(N,t))$ and summing over the positive terms gives a strict
upper bound of $G(N)$ on their total, a contradiction.

## What Lean checks

In [orchard_330.lean](orchard_330.lean), take $j=1$ when $u=0$ and
$j=u$ otherwise. The integer variable pair $z,b$ with $b>0$ represents
$z/b=100j(t-d)$. The function 'need' is $400G$. The rational pair
'ratio' represents $400jD_a/k$, with $k=u-9$ for $u>0$ and 1 otherwise.
The polynomial 'poly' is the difference
in (4) multiplied by $400\cdot90000\,j^2 b^2$ and the denominator of
that pair. The kernel checks the signs at every listed size and row.
The proof extends them to the whole rational interval and all $N\ge N_0$.
The input for this range is the existence of a failed comparison on
one such row. Larger sizes pass to [the 384 module](orchard_384.lean).

The geometry, passage to the numerical input, Python checks of coverage
and allocations, and lower construction remain outside Lean. Thus this
is a conditional manuscript threshold. It does not determine the smallest
threshold or give an exception at 329.
