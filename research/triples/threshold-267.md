# A conditional threshold of 267 for the orchard formula

For every integer $n\ge267$ the [unified Lean entry](orchard_267.lean)
rules out the indicated numerical input. A proof of the real formula
requires the reduction from a real configuration. The additions here
are at $n=267,268,269$ and continue with [270 to 281](threshold-270.md)
and [282 to infinity](threshold-282.md). The matching [real construction](cubic.md)
applies throughout.

## How the new cases enter the same comparison

Use the same two systems of cuts for the [six-direction inequality](six.md)
and both [five-column cover prices](components282.md#common-cuts-and-integer-rounding).
All denominator clearings and the summation use integers.
The same proof of the [smooth cap](chain-caps.md) works with the
[one-parameter scan](near-scan.md) and the extra rate checks
for smooth sizes through 220. Thus $A\le160$ for the largest smooth
size. The conic bound 86, the line bound 24, and the second-size
and repeat calculations hold as before. The [common comparison](orchard_components.lean)
proves the conic conclusion from its cost inequality also here.
For the mixed and repeated path estimates $x$ counts the largest
number of exterior smooth originals on a different integral cubic,
with minimum 33. Take any such parameter, say 33, when $A\le89$.

Use [the grid loss](mesh.md) on each integral cubic of smooth size
$a\ge42$. For smaller $a$ the [previous profile certificate](chains.md)
still gives zero excess. The new [1,870 profile records](curves_mesh.csv)
are the two upper hulls on either side of $j=a$, using the new
diagonal. The [calculation](check_mesh_profiles.py) uses the original
allocation and a new capacity. The [reverse check](audit_mesh_profiles.py)
computes the capacity by trying each outlier count and each permitted
number of holes and verifies all omitted records before pricing.
Write $j$ for the number of chains in retained classes and $w$ for
their six-direction count after the exception payment. Throughout,
$w$ may be set to zero when there is no positive price contribution.
The upper hull controls all positive parts at $18\le p\le27$,
including all nonnegative repeat charges.

For $N=\max(268,n)$ demand at least
$$H(N,p)=N^2-45N+266-(19N/2-71)p.$$
At 267 the divisibility term $(44+19p/2)\delta$ pays the shift.
We also use the actual demand
$$H_{18}=n^2-216n+1544+215\delta,\qquad \delta=2[3\mid n].$$
The same cuts, chains and retained classes work for both demands.
Keep the [original incidence parameter](threshold-282.md#incidence-bound-and-reserve)
$t$ throughout. For $A\le89$ use no removal, otherwise remove one
largest cubic $C$. The [140 comparisons](bands_mesh.csv) in 32 boxes
use the same unshifted normalisation and the same form of row as
the [270 comparison](threshold-270.md#selecting-an-interval).
All cost and size caps use the actual $n$. The only new reserve and
the separate corner of the parameter range are explained below.

## A second reserve at zero repeat charge

Write $k=n-A$ and $Z=n^2-3Ak-4-\delta$. If $x\le42$, the
[mixed-triple comparison](mixed.md) works at price 18 with coefficients
$3/7$ on the inequality at pivots in $I$ and $18/7$ on the one at
pivots in $O$. The combined price is at most 18. Thus
$\mu=12/7$ suffices. Write $B=w+4j$ on $C$ when $w>0$, and
$B=0$ otherwise, and $e_p=(w-pj)_+$ on $C$. In the mean
$$\overline{12B-7e_{18}}\le 12Z-7H_{18}=L.$$
If the row's repeat charge is zero, it suffices for its reserve $R$
at price $p$ to satisfy $L>0$ and
$$R(5w+174j)\ge L(w-pj)$$
for every hull record on the removed cubic. Indeed when $w>pj$
the factor on the left is exactly $12B-7e_{18}$. The same inequality
holds between records by linearity and for any $w\le18j$ immediately.
Consequently $L e_p\le R(12B-7e_{18})$ even at zero excess.
Average to obtain $\overline{e_p}\le R$.
Only this comparison and the [previous reserve](chains.md#turning-3-into-a-reserve)
are used. The checker can choose the applicable comparison separately
for each removed size in a box. The first comparison always uses the
actual $H_{18}$ even at 267.

## The direct case with $154\le A\le160$ and $x\le42$

Write $L_O$ for six times the number of exact triples in the
complement, $Y$ for the pure recognitions in $I$ on the other
contributing curves, $g$ for the total positive excess at 18.
The hull gives $5w\le442j$, hence $21e_{18}\le16B$.
Use the same $S,b,\nu$ as in the [smooth payment](chain-caps.md#pay-for-the-missing-smooth-pairs-directly)
in each system. Then $Y\le\nu$, since each of these other recognised
triples has all its pivots assigned in different-curve interiors,
precluding even a shared end on $C$. Also $B+Y+L_O\le Z$.
The mixed comparison now gives
$$21g\le 16Z+5\nu+20L_O.$$

Let $J$ be the actual eight-unit payment in the given system.
Set $U=k(A-k+1)$ and $W=9A+51$. Then $S\ge U+L_O$ by counting
the pairs in the complement, including nontriples. The estimate
$$J\ge 8Ak/9+S+8b+4\nu/5,\qquad
 15(A(A-1)-S)\le Wb+45\nu$$
gives
$$L_O+\nu/4\le
  \frac{(9J-8Ak)W-1080A(A-1)}{9(W-120)}-U.$$
The coefficient of $\nu$ retained before weakening to $1/4$ is
$(4W/5-360)/(W-120)$. Put $d$ equal to this upper bound on
$L_O+\nu/4$ with $J$ replaced by $87(n-\delta)-630$ in the mean.
The integer comparisons give $21H_{18}>16Z+20\max(0,d)$ in all 21
cases. The least difference **divided by 21** is $103288/3951$,
at $n=268,A=154$. The two systems may have different prices.
[The Lean calculation](orchard_mixed.lean) takes their sum.

## Rechecks and proof boundary

The [primary pass](check_mesh_range.py) checks 27,054 residual cases,
3,449 reference quadratics and 21 direct bounds. Its minimum positive
demand is 8, and the least reference quadratic is
$31521677/512500000$ at $N=268$, $u=91$, $v=95$, price $21.12$,
charge 3, other size 47 and $t=45.523$.
The [independent pass](audit_chain_range.py) with the `--mesh`
option reads back the [Lean tables](orchard_mesh_data.lean), compares
them to the CSV files, substitutes each actual size in the original
quadratics and recomputes both kinds of reserve. Its [per-integer log](every-mesh-n.csv)
contains 27,534 size cases, 112,563 reserve comparisons and 10,347
quadratics verified by Bernstein subdivision.

[The row proof](orchard_mesh_rows.lean) and [the box proof](orchard_mesh_boxes.lean)
check the entries, costs, placement of each parameter pair, and all
scalar comparisons in Lean 4.36. The theorem `OrchardMesh.exclude_from_267`
uses `OrchardMesh.Input`. Its first branch takes the direct arithmetic
data or the incidence accounts at each eligible price. It then invokes
the 270 entry for every larger integer. The statements on the upper
bound and maximum take the real-geometric reduction as an explicit
hypothesis. They do not construct the paths, prove the projection and
arrangement lemmas or verify the allocation algorithm in Lean.
