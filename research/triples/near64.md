# Odd ordinary degrees at 64 and near-full two-path selections

Use the [frontier hypotheses](frontier60.md). A hypothetical
violation at size 64 has [exactly 60 ordinary lines](euler65.md)
and no line with four originals. Let $m=49$ or $50$ be the smooth
population of a largest integral cubic and $k=64-m$. We exclude
both cases.

## Parity at every selected point

Each original has odd ordinary degree, since the other 63 originals
are partitioned into pairs on three-point lines and singletons.
For $u$ selected smooth originals and $d_z$ internal partners in
nominal triples at $z$, require
$$
 64-u+\sum_z\max(1,2u-65-d_z)\le120 .
$$
At most $64-u$ of the other selected partners can use an outsider.
The [selection demand](selection63.md) is
$$
 B=\max\{D-60+\lceil(64-u)/2\rceil,
              \lceil(D+(64-u)(2u-63)-60)/3\rceil\},
 \qquad D=\binom u2-3T.
$$
As before this is the minimum number of exact triples with two
selected originals. When the selection lies in a closed coset its
order must be at least the [grid threshold](twopath65.md#selections-and-order)
computed with $n=64$ and 60 defects.

### One path

For 46 consecutive points the order is at least 83 when $m=49$
and 91 when $m=50$, or infinite. Indeed a nominal triple forces
closure of the translate of the step subgroup, and zero internal
triples are impossible by $B$. Reflect a realized sum into
$0\le t\le67$. Through sum 60 count every internal partner by
residue at all allowed orders through 136. The last represents
the literal case. All fail the odd-degree test. For $61\le t\le67$
use the [shared width calculation](arc65.md#widths-on-one-path).
There is only one literal sum, and the minimum gaps are 5 and 4
respectively.

For $m=49$ we also exclude a path of size 45 with sum $63$ through
$69$. Reflect to $63\le t\le66$. Its order is at least 83, so
only the one literal sum occurs. After the exterior width bound
and the possible tangents, the remaining four smooth originals
must supply respectively at least $43,40,41,41$ chords. For any
order $q$ collect the multiplicities of residues
$t-i-j\bmod q$ outside the selection for $0\le i<j\le44$.
Even the top three fall short, so all four smooth spares have
such labels, necessarily distinct. Test every four meeting the
demand and count internal partners again on the entire 49-set.
The 33,155 tests all contradict parity. Orders through 177 suffice
because the selected and signed spare ranks are all in $[t-87,t-1]$
and no nonzero difference from the required triple sum reaches 177.

### A split

Use the [pseudoline pair test](arc65.md#a-full-oval-and-one-path)
for splits at 46. This time also check $N\ge30$. Both minimum
gaps are 13. At 45 the additional enumeration uses the following
numbers. The variables $r,Z$ respectively denote the baseline for
pseudoline pairs at a point with an oval secant and the global
budget for excess over it.

| Oval | Pseudoline path | $r$ | $Z$ | Distinct lists of pairs summed over residues |
|---:|---:|---:|---:|---:|
| 25 | 20 | 7 | 0 | 0 |
| 26 | 19 | 6 | 8 | 2914 |
| 27 | 18 | 5 | 15 | 34980 |
| 28 | 17 | 5 | 10 | 9270 |
| 29 | 16 | 5 | 6 | 1234 |

The [increasing-ratio enumeration](arc65.py) and the
[reverse enumeration over every cut](audit_arc65.py) check these
weights and counts. The size-45 exclusion at 49 has minimum gap one.

## Spares on two paths

Use the [two-path tests](twopath65.md#an-aab-triple-and-two-actual-paths)
with $n=64$ and the odd-degree condition, for domains of combined
size $u\ge48$. Two refinements handle the remaining cases.

**A single interval with holes.** Use the same translation and
reflection as in the [interval argument](twopath65.md#two-paths-inside-one-interval).
The 48 selected ranks $I$ now have span $S=47$ or 48, and there
is one literal sum $\sigma$. Every exterior point can supply at
most one chord per hole in $[0,S]\setminus I$. Remove these
directions and all selected tangents. Apply the two lists of
[shared widths](arc65.md#widths-on-one-path) to the remaining
chords on the entire span. The low and high inequalities, order of
the lifts and disjointness of the available pairs all persist on
deleting ranks.

When a smooth spare occupies a hole, no exterior chord can use it
as third root. Accordingly, start with an allowance $k$ per hole.
For each outside residue $b$ of multiplicity $c_b$ among
$\sigma-i-j\bmod q$, $i,j\in I$, $i<j$, give the spare a net
allowance of
$$
 \max(0,c_b-k[b\le S]),\qquad b\notin I .
$$
Use the sum of the largest $m-u$ allowances. Try orders from the
grid threshold through the larger of that threshold and $2S+1$.
All larger orders give the same multiplicities and the same
membership in $[0,S]$. This excludes the 50 shifted cases at
$m=49$ and the 24 at $m=50$.

**AAB and BBB with one spare.** Here $m=49$, $(x,y)=(28,20)$
and the only internal sums are AAB at $t$ and BBB at $j$.
The shared origin difference satisfies $2\delta=(t-j)h$ for step
$h$. Use the [spaced-sum calculation](fan-labels-dense.md#internal-and-cross-defects)
to bound the number $b$ of selected pairs completing at the
remaining smooth original. A pair with $p$ entries on the second
path and sum $i$ has weight $2i+p(t-j)$. Remove pairs already
completing at a selected point, including tangencies. Different
weights at one spare differ by at least the closed order threshold.
Equal weights of opposite parity at one spare would give
$\delta=(t-j)h/2$ with even $t-j$ and overlap, since
$-2y<t-j<2x$. At each weight take the larger parity count.

The spare has at most $2b$ selected partners through pairs of
selected points and at most 15 more via other outsiders. Its
ordinary degree is therefore at least $48-15-2b$. This improves
the one unit already counted in the parity test by
$\max(0,32-2b)$. All ten cases fail the improved test.

## Costs

At $P=48$ take 181 as single-class bound and 175 as the cutoff
for the [two-largest-class test](pair_profile.py). The full mixed
pair is excluded. In the price test on AAB ranks, padding covers
combined lengths through 47. At each larger length check all sums
separately. The two-path arguments above exclude every domain
above the single-class or piece bound, 84 sums at $m=49$ and
129 at $m=50$.

One extra pair comparison at 49 uses lengths 27 and 21 with AAB
sum 36 and BBB sum $28,\ldots,32$. A connected BBB piece on
any of these sums has nonpositive unmarked price by the interval
test. The two-path enumeration shows that only the two specified
sums can remain. One spare permits no third segment and, even
with all four endpoints, no different step can use twelve points.
Thus it suffices to price the single profitable class.

Use $\lambda=5/2$ in the [ear comparison](rays65.md) and add
15 per primary for marks. The demand is $190481/356$.

| $m$ | Triple budget | Piece and unmarked primary | Secondary packing | Total | Gap |
|---:|---:|---:|---:|---:|---:|
| 49 | 314 | 486 | $57/2$ | $1059/2$ | $1979/356$ |
| 50 | 332 | 504 | 16 | 535 | $21/356$ |

The [main calculation](near64.py) uses partner counts from sums.
The [other calculation](audit_near64.py) checks every ordered
partner in the four-spare case, tries the spare assignments to
holes directly, and prices the classes forward. It reuses the
initial two-path survivor list. Both calculations are included
in the [frontier replay](verify_frontier60.py).
