# A conditional threshold of 270

The proposed interval for the real orchard formula is
$$t_3(n)=F(n)=\lfloor n(n-3)/6\rfloor+1\qquad(n\ge270).$$
The conclusion requires the real-geometric reduction. There is a
[Lean exclusion of the numerical input](orchard_270.lean) for the whole
interval, including [282 through infinity](threshold-282.md). This note
describes the additional argument at $270\le n\le281$.

## Inputs

Assume a violation. Use [the common cuts](six.md) with five columns
for the component estimates and six for counting whole triples.
The [smooth cap](chain-caps.md) gives 160. The [chain calculation](chains.md)
uses the same two cut systems, counts common ends and charges for repeated
paths through a pivot. For all rational prices used below, the average
of the sum of the individual positive excesses is at least
$$H(n,p)+(44+19p/2)\delta,\quad H(n,p)=n^2-45n+266-(19n/2-71)p,$$
where $\delta=2[3\mid n]$. The price range is $18\le p\le27$.
Use a common reference $N=\max(n,N_0)$ on each block.
At $n=N_0-1$ the divisibility saving pays
$H(n+1,p)-H(n,p)=2n-44-19p/2$ throughout this price range.
At other sizes simply keep $H(n,p)$. The component and repeat
budgets always use the **actual** $n$.

Let $A$ be the largest smooth size among all integral cubics with at
least 42 smooth originals, or zero for the empty family. The two
systems use this same family. As in [the incidence bound](threshold-282.md#incidence-bound-and-reserve)
there is one rational $t\ge0$ satisfying
$$
 t=9\sum_D\frac{(a_D-t)_+}{a_D-9},\qquad
 \sum_D\frac{(a_D-t)_+^2}{a_D-9}\le N-\frac{t^2}{9}.
$$
Take $u=0$ for $A\le89$. Otherwise remove one largest curve, take
the exterior count $33\le x\le160$ defined in [the payment proof](chains.md#a-residual-payment-on-the-largest-curve)
and choose a box $90\le u\le A\le v\le160$, $l_x\le x\le r_x$.
Here $u^2>9N$ ensures $u>t$. On the remaining curves put
$$
 W=N-t^2/9-\mathbf{1}_{u>0}(u-t)^2/(u-9).
$$
The same incidence argument gives a sum at most $W$ and $W\ge0$.

## Selecting an interval

The [certificate](bands_chains.csv) covers the following blocks.
The two endpoints in the scalar variable are scaled by 1000.
The price is scaled by 100. The integer repeat charge $d$ and
the reserve $R$ use the original units.

| Actual sizes | Reference $N_0$ | Last size | Boxes | Scalar intervals |
|---|---:|---:|---:|---:|
| 270–272 | 271 | 272 | 31 | 128 |
| 273–275 | 274 | 275 | 17 | 66 |
| 276–281 | 277 | 281 | 10 | 50 |

For the common small case $R=d=0$ and the remaining cap is 89.
In each other box take every permitted $A$ separately. Maximise the
integer bound $C_2$ of [the repeat estimate](chains.md#turning-3-into-a-reserve)
over every actual size and exterior count in that box, also including
zero. Check (4) there against $R$ at every listed price. The remaining
size cap is checked using the actual second-size bound for every $n,A,x$.
For that row we therefore have
$$\sum_D E_{p,d}(a_D)\ge G=H(N,p)-R.$$
Every positive term is included once per curve.

The [primary checker](check_chain_range.py) verifies $G>0$ and, for
each permitted size $a$ with $E_{p,d}(a)>0$,
$$a>t,\quad G(a-t)^2>(a-9)E_{p,d}(a)W.$$
There are 7,165 comparisons at the reference sizes. The smallest
positive reference difference is $4066967/307031250$ at
$N_0=271$, $u=140$, $v=149$, $a=43$, $p=18.48$, $d=3$, $t=41.204$.
The smallest demand after the reserve is $33/100$ at
$N_0=271$, $A=137$, $p=19.62$, $d=14$. The least derivative margin
at a right endpoint is $4247/250000$. On seven rows no allowed
size has positive excess. These still require positive demand.

As in [the summation argument](threshold-282.md#the-finite-certificate-and-the-summation),
either there are no positive terms and the demand cannot hold, or
summing gives $GW>W\sum E_{p,d}\ge WG$, a contradiction even at
$W=0$. The [direct recomputation](audit_chain_range.py) substitutes
the unshifted expression for $W$ at each integer and uses quadratic
Bernstein subdivision, rather than comparing derivatives. It checks
110,136 size cases, 490,032 reserve tests and 27,126 quadratics.
The [per-integer report](every-chain-n.csv) includes all twelve sizes.

## Lean boundary

The [data module](orchard_chain_data.lean) records the 1,726 profile
records including implicit zeros and all 244 intervals. The
[price and box module](orchard_chain_boxes.lean) computes the residual
comparison, checks the reserve and verifies coverage of $A,x$.
The [row module](orchard_chain_rows.lean) subtracts the repeat charge
from each hull record, verifies all scalar comparisons in the kernel
and checks the intervals meet the terminal root. Both ranges use
[the same scalar proof](orchard_scalar.lean) in original coordinates,
including every normalising factor and the list summation.

The [single entry point](orchard_270.lean) gives
`OrchardChains.exclude_from_270` for arithmetic input,
`OrchardChains.conditional_upper_270` with an explicit reduction
hypothesis and `OrchardChains.conditional_maximum_270` with the
additional realisation and count hypotheses for the lower bound.
The exact allocations, the deductions from the arrangement and
the construction of real points are separate obligations outside
these statements. In particular kernel acceptance does not establish
the geometry of joining strips, the validity of the local credits,
or a theorem on real point sets by itself.
