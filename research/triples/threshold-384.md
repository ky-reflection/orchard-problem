# A whole-triple descent to 384

**Manuscript result, conditional on the stated geometry.** For an arrangement
satisfying the reductions below, the real orchard upper bound is
$$t_3(n)\le F(n)=\lfloor n(n-3)/6\rfloor+1\qquad(n\ge384).$$
We prove the numerical contradiction for $384\le n\le573$ in a single
argument. For $n\ge574$ use [the archived descent](../../docs/descent/README.md).
The construction and smooth-cubic theorem are in the
[reference manuscript](../../docs/derivations.tex). The new branch
does not depend on the 469 or 492 numerical arguments. It uses the
real [projection and determinant lemma](../../docs/descent/oval-review.md).

## Starting accounts

Assume a violation. Write $t_2$ for ordinary lines, $y=t_4$,
$X=\sum_{i\ge5}\binom i2t_i$, $\delta=2[3\mid n]$, $T=n-4-\delta$,
$E=2t_2+12y+2X$. Use the [one-sided strips](../../docs/descent/one-sided-strips.md)
with [switching cuts](../../docs/descent/switching-strips.md), fixing ties as in the
[two-omission proof](../../docs/descent/two-omissions.md). The pencil bound supplies at
least fifteen vertices on every support. Let $B$ count occurrences and
$U$ count actual ordered omissions. Our inputs, including the
[transverse price](../../docs/descent/transverse-803.md) and
[strip deficit](../../docs/descent/strip-deficit-796.md), are
$$
\begin{aligned}
t_2+6y+X&\le T,\\
J=10B+U&\le106t_2-360+216y+19X\le106n-784-420y-87X,\\
K=30B+U&\le305t_2-1080+672y+58X,\\
B&\le10n-76-8X .
\end{aligned}
$$
Both prices are on the same paths. Throughout, the first price can also
be read pivot by pivot as $J_p=10b_p+u_p$ before summation.

## A cap and a second-largest bound

The [initial comparison](../../docs/descent/descent-376.md#a-uniform-cap) bounds conics
by 124 original points and integral cubics by 175, using
$176(n+20-176)>106n-784$. No line has size 35 since $\binom{35}2>569$.
The [factor tests](../../docs/descent/one-sided-strips.md#a-strip-with-only-four-seed-rows)
thus allow at most 174 partners on any strip. Every pivot costs at least
30 since $383-2(174-10)>30$. For a cubic with $a$ original points including
a possible singularity, an exterior pivot costs at least $a+b_p$ by
Bézout, hence at least $a+2$ using coverage for $b_p\le1$.

Take a largest integral cubic $C$. For $149\le a\le175$ the margin
$(a+2)(n-a)+30a-106n+784$ is at least 35 by concavity and the lower
endpoint in $n$. On $126\le a\le148$ it is at least $-3116$, so $X\le35$.

In this last range use 60 inside. At an interior pivot on a line of size
at least four allow a loss of 30. There are at most $4y+X/2$ such pivots.
Every remaining interior pivot below 60 uses $C$, since otherwise
$a-1\le8b_p+u_p$. Reserve one such occurrence. The remaining $m=b_p-1$
satisfy $2\le m\le4$, $u_p\le49-10m$, since $n-a\ge236$ and at most
147 exterior partners per strip are now possible. As in
[the shared factor comparison](../../docs/descent/cap-below-574.md#interior-pivots-and-shared-factors),
keep only nonlinear factors other than $C$. Their union covers the
exterior except for actual omissions and points on lines of size at least
six, the latter numbering at most $2X/5$. Each such factor contains the
pivot because it is clean. For two members the common coverage is at
least $236-2\cdot29-14>9\cdot4^2$. A nonlinear factor must be shared.
Fix a member of smallest $m$. Each of its factors contains at most eight
other points of $C$. Thus the total clean loss is at most
$\max_{2\le m\le4}(1+8m)(50-10m)=510$. But
$$(a+2)(n-a)+60a-510-106n+784\ge154,$$
and the unclean loss fits the $y,X$ deductions. Hence $a\le125$.

If $109\le a\le125$, any other integral cubic with at least 96 original
points would give cost at least 98 at all but at most nine interior
pivots. This contradicts
$$(a+2)(n-a)+98(a-9)+270-106n+784\ge675.$$
We have the choice of cap 108 for all curves or cap 125 with at most
one curve above 95. Every integral cubic has an exterior original.

## Uniform charges at a rational price

Select a single occurrence per covered column on each support. Use
[the simultaneous recognition lemma](whole.md), with $M_C$ the number
of deep outgoing directions at fully recognised triples of $C$.
Let $D$ count deep directions on reducible occurrences and $m_C$ the
number of occurrences on $C$. We have
$$n(n-1)\le8B+3U-2E+D+\sum M_C.$$

For $22\le p\le82$ combine $J,K$ with coefficients
$3-(p-22)/20,(p-22)/20$. The [common price calculation](../../docs/descent/moment-648.md#4-the-common-reference-price)
allows $1260+36.9(p-22)$ per $y$ and $261+8(p-22)$ per $X$ over price
$p$ on the reducibles. Use the following minimum prices.

| range | minimum $p$ | excess $z$ per off-conic pivot |
|---|---:|---:|
|384–424|22|308|
|425–468|25|340|
|469–485|28|345|
|486–573|31|384|

Off-conic occurrences have at most 116 deep directions. At a given pivot
with $m>0$ such paths the total excess is at most
$\min((116-p)m,n-4-(6+p)m)$. The pivot lies on a line with at least four
points, so loses at least three partners. The $4m$ shallow columns have
at least $3m$ distinct positions even on a circle and do not overlap
deep columns. This proves the claimed upper bounds $z$.
In particular $4z$ fits the $y$ deduction and $z/2$ fits the $X$ deduction.

For all other reducible occurrences use $2L-8$ deep directions where $L$
is the largest line size. A positive excess needs $16\le L\le34$. Set
$x=\binom L2$. The off-conic pivots on lines of at least five points
number at most $L+(X-x)/2$ by first setting aside that largest line.
Consequently it suffices to check
$$zL+(2L-8-p)_+(10n-76-8x)\le (261+8(p-22))x$$
at the top of each range and its minimum price. The table and these
inequalities are checked in [check_dual.py](check_dual.py). This gives
$$
\sum_C (M_C-pm_C)_+\ \ge\ H(n)-pB_0(n)+(95.1+9.95p)\delta,\quad
H(n)=n^2-96.1n+668.4,\quad B_0(n)=9.95n-75.8.
\tag{3}
$$
At 384 the right side strictly exceeds $H(385)-pB_0(385)$ for all our
prices. Henceforth write $N=\max(385,n)$ and use the latter functions
at $N$, dropping all other divisibility savings.

## A bound on the excess for one curve

Now $a$ counts only the smooth original points of an integral cubic.
By the [label inequalities](labels.md) only $49\le a\le125$ with
$k=k(a)>p$ can contribute. For those write $A=a^2-3a-60$. On writing
$m=m_C$, if the excess is positive it is bounded by
$$\min\{(k-p)m,A-(p+6)m\}$$
by [the diagonal](whole.md#the-diagonal-available-on-each-cubic).
This gives $E_p(a)=A(k-p)/(k+6)$. On $55\le a\le74$ insert the further
line $(k-3-p)m+3L(a)$ from (2). The breakpoints of the lower envelope
are $L=L(a)$ and $m_2=(A-3L)/(k+3)\ge L$. Use there
$$E_p(a)=\max\{(k-p)L,(k-3-p)m_2+3L\}.$$
Elsewhere take zero when $k\le p$. The occurrence count may be any
nonnegative integer. No rounding at the breakpoints is needed.

## A scalar dual of the weighted intersection bound

Take the distinct integral strip cubics with $a\ge49$. Define $t$ by
$$ w_C=\frac{(a_C-t)_+}{a_C-9},\qquad t=9\sum_C w_C.$$
There is a unique nonnegative solution, since the right side is
continuous nonincreasing and eventually zero. It is rational by solving
on the active linear piece. This choice is independent of the price.
Let $S=\sum a_Cw_C$. Weighting every smooth original point by the sum of
its curve weights, Cauchy and Bézout on distinct cubics give
$$S^2\le n\left(9(\sum w_C)^2+\sum(a_C-9)w_C^2\right)=nS.$$
The equality follows from $a_C=t+(a_C-9)w_C$ for positive weights.
Thus, including the case $S=0$,
$$\boxed{\sum_C\frac{(a_C-t)_+^2}{a_C-9}\le N-t^2/9.} \tag{4}$$
In particular $0\le t\le3\sqrt N$. Keeping the positive part is necessary.

## Interval certificate and contradiction

The 37 rows are in [the checker](check_dual.py) and in
[the Lean module](orchard_384.lean). Choose a row covering $N,t$.
In the first block with $t\le43$, use cap 108 with $R=0$ if possible.
Otherwise use cap 125 with $R=2500$, since only one curve can exceed 95.
Every other row uses cap 125 with $R=0$. The row gives a price $p$ in
the required range. Put
$$G(N)=H(N)-pB_0(N)-R,\quad D_a=(a-9)(E_p(a)-R[a>95]).$$
We have $G(N)>0$ and, whenever $D_a>0$ and the size is allowed,
$$a>t,\qquad G(N)(a-t)^2>D_a(N-t^2/9). \tag{5}$$

Indeed write $N_0$ for the first size of the block, $[l,r]$ for its
specified subinterval of $t$. At $N_0$ the difference is a quadratic
minimised at $t=G(N_0)a/(G(N_0)+D_a/9)$ clipped to $[l,r]$.
The remaining terms in powers of $N-N_0$ are nonnegative by
$G'(N_0)(a-r)^2\ge D_a$ and $a>r$. The [exact output](dual.log)
has 2476 positive tests. The smallest reference quadratic is
$708489/12500$ at $N_0=385$, $a=60$, $p=551/20$, $t=56.80$.

By (3), even after the allowance $R$ the sum of positive remaining
excesses must be at least $G(N)$. Some such curve therefore exists.
If $N=t^2/9$ this contradicts (4) since $a>t$. Otherwise multiply (5)
by $1/((a-9)(N-t^2/9))$ and sum on those curves. Equation (4) bounds
the sum strictly below $G(N)$, again impossible.

## Exact scope

The Lean input 'Bad' is the existence of one failing comparison in (5)
for a listed row and allowed size with positive $D_a$, using $z=100ct$
and $c>0$ integral. 'need' is $400G$, the pair 'ratio' represents
$400D_a$, and 'poly' clears (5) by the positive factor $400\cdot
90000c^2$ times the denominator of that pair. Lean checks the coefficient
tests in the kernel, proves the inequality for every rational point of
each interval and every $N\ge N_0$, then invokes the 574 arithmetic.
The derivation of this input, including the incidence lemmas, interval
coverage, accounting, allocation checks, and the lower construction is
outside that theorem. The continuous threshold is a conditional research
result. No counterexample or optimality statement follows at 383.
