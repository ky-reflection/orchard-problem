# At most one extra three-point line at 60 through 65

Assume the geometric inputs of the [frontier calculation](frontier60.md).
Write $M=\lfloor n(n-3)/6\rfloor+1$ and let $m$ be the largest
smooth population on an integral cubic as there. The numerical
implications are

| $n$ | Construction $M$ | Upper bound | Possible $m$ if $t_3>M$ | Among these, possible $m$ with a high line |
|---:|---:|---:|---|---|
| 60 | 571 | 571 | None | None |
| 61 | 590 | 591 | 30–49 | None |
| 62 | 610 | 611 | 38–49 | None |
| 63 | 631 | 631 | None | None |
| 64 | 651 | 651 | None | None |
| 65 | 672 | 672 | None | None |

Here a high line has at least four originals. The exact comparison
at 63 is [separate](selection63.md). The table includes the
[circle centre argument](centres62.md) at 61 and 62, the
[four-curve test](overlap61.md) at 61, [separated rays](crown61.md) at both sizes, the
[mark pivot bounds](pivots62.md) and [rational price](narrow62.md) at 62, the [three-rate
comparison](opening60.md) and [last seven sizes](last60.md) at 60,
[sizes 42 and 43](joint64.md), [44](last64.md), [45 and 46](deletion64.md),
[47 and 48](outer64.md) and
[49 and 50](near64.md) at 64, alongside
the subsequent exclusions at 65 for [size 45](peak65.md),
[sizes 46 through 48](arc65.md) and [sizes 49 through 52](twopath65.md).
The remaining upper bounds
allow a single extra line. At equality the number of deficient
pairs is $f=n-4-2[3\mid n]$. In the absence of high lines this is
also the number of ordinary lines.

## High vertices in the face calculation

Keep the [ear and retained mark charges](rays65.md), the
[rim comparisons](polyfan_rim.md) and the [face entries](faces67.md#matching-at-edges-and-faces).
Allow high neighbours H in every regular and ordinary star.
Use the following conventions.

* In the **owe** comparison a one-failure ordinary end claims
  only if it has no high neighbour. The triangular side of the
  XX edge then has a regular apex. The [adjacent ordinary test](../../docs/descent/ordinary-gaps-858.md#two-local-reserves)
  still forces a second failure at the offered end. Use only
  offers on edges with exactly one failed side.
* A triangular RX side with high third vertex has code H.
  Across an RR side of an XRR triangle, code 2 includes both
  an R apex and an H apex. These are the same readings from
  either end of the RX edge. In the free RRR triangle entry
  allow exterior H with the same label at both ends.
* For a **+strong** claim the middle apex is G and at least
  one flank apex is G. A flank with code 2 could now be high.
  In the order $X,B,V_2,T_A,V_1,W$ of the [interior offer](corner68.md#matching-the-new-charges),
  a high $V_1$ gives the offer directly at $A$, since it is
  neither G nor R. The refinement omitting the offer for an
  ordinary apex does not omit a high apex. Thus the proof with
  no offer still has the required regular flank. In **+allg**
  and **+bend** all three apices are G. For the **+flex**
  claim at a run of five with no deleted ear, the ordinary
  offer with exactly three R neighbours covers a nonregular
  fourth neighbour of either type. The remaining marks still
  have regular fourth neighbours and obey the same six-mark bound.
* Set the failed-corner entry $s$ to zero at H and at each
  corner incident to a boundary edge ending at H. Allow an
  exterior H elsewhere. On a quadrilateral with no H corner,
  the free sum is still nonpositive. In particular two exterior
  X! flags on the same side would themselves certify all four
  regular neighbours of the exterior X. The opposite Xo test
  also concerns ordinary vertices with four regular neighbours.
  Neither test needs a global exclusion of H.

For an unmatched claim at a failed corner use the same upper
sum $b$ as in the [complete face calculation](faces67.md#matching-at-edges-and-faces).
It too is zero at H and at corners with H on either boundary ray.
Every priced corner satisfies $5(s+b)\le3E$. On a quadrilateral
with a high corner at most one priced corner remains, costing
at most $3E/5$. On a face of length $d\ge5$ the total is at
most $3Ed/5\le3E(d-4)$. This fits the [Euler allowance](polyfan_peak.md#euler-allowance)
$E(3(d-4)+h_d)$, where $h_d$ counts high corners on the face.
The [small-piece comparisons](rays65.md#small-pieces) are unchanged.

Put $e=\binom n2-3t_3$. The resulting lower bound on the sum of
marked curve charges, before the high-line additions, is
$$
 D(e)=n(n-1)-e(2+X+4E)+12E .
$$
Use $P=4p$ and the [integer table](euler65.csv). At $P=48$ both
columns have $E=16,A=35$, with $X=-8065/1951$ at $\lambda=3/2$
and $X=-96497/21360$ at $\lambda=5/2$. For each high line add
the [net contribution after reducible pieces](faces67.md#excluding-high-lines)
using its actual multiplicity and the current $n$. It is positive
throughout. At $P=48$ the least addition is $6(X+64)+64-280$.
The comparison with $D(f-3)$ is especially useful. Indeed
$t_3\ge M+2$ gives $e\le f-3$.

## Populations and prices

At 61 for $27\le m\le41$, and at 62 for $27\le m\le43$, use
the [scalar prefix comparisons](rays65.md#comparing-against-any-configuration)
with $\lambda=3/2$. At $P=48,54$ strengthen the original column
to at least $D(f)$ plus the least high-line addition. This is valid
if there is a high line **or** $e\le f-3$, since that strengthened
amount is less than $D(f-3)$. All comparisons are strict, ruling
out both possibilities in these ranges.

For the other sizes use $P=48$. In the following table use
$\lambda=5/2$ at 61 and 62, and $3/2$ otherwise. At the smaller
$m$ use the [nominal budget](frontier60.md#piece-and-curve-bounds)
directly. The fourth column begins the improved primary bounds.

| $n$ | Range tested | Selection $s$ | First improved $m$ | Total upper charges in order |
|---:|---|---:|---:|---|
| 60 | 38–48 | 44 | 45 | 420, 420, 450, 444, 462, 480, 504, 457.5, 471, 493.5, 525 |
| 61 | 42–49 | 45 | 45 | 486, 510, 528, 516, 505.5, 511, 526.5, 526.5 |
| 62 | 44–49 | 46 | 46 | 546, 570, 558, 547.5, 535, 526.5 |
| 64 | 42–50 | 47 | 48 | 570, 552, 564, 588, 612, 636, 582, 583.5, 609 |
| 65 | 45–52 | 48 | 50 | 606, 624, 654, 678, 714, 637.5, 651, 679.5 |

For secondaries use the [balanced prefix recursion](faces67.md#final-comparisons)
with common nine allowed even between two positive 21-circles.
Add $6\lambda$ to a new unmarked primary. An old primary already
includes nine mark units. Every total is less than $D(f-3)$.
For the high-line exclusions compare instead with $D(f)$ plus one
net addition, omitting $m\ge43$ at 61 and $m=45,46$ at 62.
In particular the bounds using $f-3$ in the next section are
never used to exclude high lines when $e=f$. The omitted cases
use the [stronger reserve and full defect budget](crown61.md).

### Selection and period tests

Use the [selection argument](selection63.md) at the indicated $s$
with $\ell=n-s$, $k=n-m$, and $D=\binom s2-3T$. The lower bound
for exact chords is
$$
 \max\left(D-f+[2\mid n]\lceil\ell/2\rceil,
 \left\lceil(D+\ell(s+1-\ell)-f)/3\right\rceil\right).
$$
Use the [two lists of levels](middle60.md#sharing-the-available-chords-of-a-segment)
with their length-dependent cutoffs. For any closed grid of order
$q$ containing at least $u\ge24$ selected originals, require some
$a$ from $u$ through $\min(q,m)$ with
$$
 (n-a)(2a-n+1)\le f+2k\lfloor(q+45)/8\rfloor .
$$
This counts cross pairs using the [finite grid bound](pencil-grid.md#a-finite-closed-grid).
Apply this test also to closed splits of order $2N$ in addition to
restoration. For nonclosed splits the only [endpoint counts](selection63.md#an-oval-and-one-path)
needed beyond the ordinary slope bounds are as follows.

| Oval $N$ | Path $x$ | Peak $p+q$ | Maximum pencils at the peak |
|---:|---:|---:|---:|
| 24 | 20 | 14 | 0 |
| 25 | 19 | 14 | 10 |
| 26 | 19 | 15 | 0 |
| 27 | 18 | 15 | 2 |
| 26 | 21 | 15 | 0 |

The resulting AAA path and one-path split sizes are at most $s-1$.
Use the [dense class enumeration](fan-labels-dense.md) with the
[ABC span restriction](tracks68.md#two-paths-and-the-primary-price).
The [class and pair table](excess65.py) gives the following unmarked
primary bounds, starting at the fourth column of the previous table.

| $n$ | Unmarked primary bounds |
|---:|---|
| 60 | 426, 450, 480, 516 |
| 61 | 462, 462, 480, 504, 510 |
| 62 | 504, 504, 504, 504 |
| 64 | 540, 552, 588 |
| 65 | 606, 630, 666 |

At 61 and 62 for $m=48,49$ bound the piece price by 504. Pad AAB
models through 47 and consider larger supports $u=x+y$ directly.
There are 10 exceptional sums at 48 and 42 at 49. Here $x\ge y$.
The least possible closed order $H$ from the cross-pair test is
83 at $m=48$ and 91 at $m=49$. Let $h$ be the step order and
$\delta$ the difference of the two origins. Fix an AAB sum $t$.
Another triple with $b$ entries from the second path and rank sum
$j$ gives $(b-1)\delta=(t-j)$ times the step.

1. With AAA or ABB, $\delta$ is a translate by
   $z=(t-j)(b-1)$ steps. The generated group is cyclic and
   $h\ge H$. Discard overlapping intervals modulo $h$. Sum all
   partner counts for $(b',j')$ satisfying
   $j'-t+(b'-1)z=0\bmod h$.
2. With only AAB and BBB and at least one BBB, the step subgroup
   has index at most two, so $h\ge\max(x,\lceil H/2\rceil)$.
   Use the two sums separately modulo this same $h$.
3. With AAB alone use $h\ge x$, excluding $h=x$ when $u=m$.
   At $h=x$ with one spare, use the [interrupted closing gap](faces67.md#two-paths-and-class-costs)
   to count at least $2u-n+1$ defects there.

A period greater than all absolute differences suffices for every
larger period and for infinite order. With $b_i$ selected internal
partners at each pivot and $\epsilon=[2\mid n]$, require
$$
 \sum_{i=1}^u\max(\epsilon,2u-n-1-b_i)+(n-u)\epsilon\le2e
$$
with the spare correction just described. Every exceptional sum
fails, using $e\le54$ at 61 and $e\le58$ at 62.

The [second check](audit_excess65.py) instead fixes two multiplicities
and requires one common divisor at least $H$ for all the determinants
$(b-1)(j'-t)+(b'-1)(t-j)$. The order of the generated group divides
every nonzero determinant by the two relations. For $b=3$ and
$t-j=2z$ with $-y<z<x$, a further exact zero determinant at even
$b'$ would make $\delta$ equal to $z$ steps, since the remaining
difference is killed by both two and an odd integer. This would
overlap the paths. When all determinants vanish, the unbounded
modulus case is included.

## The additional exclusion at 62

At $m=27$ we already know there is no high line. Now use $P=54$,
$\lambda=3/2$ in the [separate ear calculation](rays65.md).
Sizes below 24 have zero price, sizes 24 to 26 cost at most
$4.5,9,19.5$, and size 27 costs at most $27+9=36$ by the
[side box bound](frontier60.md#piece-and-curve-bounds) and six marks.
Every positive piece needs at least 30 sites. Thus at most
$\lfloor62\cdot61/180\rfloor=21$ rows occur. For each decreasing
prefix of length $q$ and size sum $S$ require
$\sum_{i=0}^{S-1}\lfloor i/62\rfloor\le9\binom q2$.
The maximum is 207, attained in the relaxation by five 27s,
one 25 and four 24s. The required amount is
$3604149/17377=207+7110/17377$, excluding the case.

## Replay

~~~text
python -B euler65.py
python -B audit_euler65.py
python -B excess65.py
python -B audit_excess65.py
python -B verify_frontier60.py
~~~

The first two checks cover 162,232 local inequalities, 13,240
reducible inequalities, all 220,760 oriented quadrilateral walks
and 216 short polygons. The other checks include pair completions,
actual oval ends, independent partner counts from triples, forward
class prices, secondary packings and the 27-point comparison.
They verify numerical consequences of the geometric inputs.
