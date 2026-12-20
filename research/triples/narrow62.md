# A rational boundary price at 62

Under the [frontier hypotheses](frontier60.md) a violation at 62
cannot have largest smooth population $m=37$. By the
[high-ray comparison](crown61.md) there would be exactly 611
three-point lines, 58 ordinary lines and no high lines. Write
$a$ for the second largest smooth population, zero if absent.

## When $a\le28$

Use [separate prices for ears](rays65.md) at $P=272/5$ and four
units per retained mark. The [integer column](narrow62.csv) gives
demand $125961/448$. All local comparisons are affine in $P$ for
fixed mark price. Use the [polygon and small-piece rules](opening60.md)
at four per mark. In particular the signed allowance decreases with
$P$ when $j\ge9$.

Work in fifths. On an interior piece of size $v$, with $j$ chains
and $s$ retained marks, take the positive part of
$$30v-68(j-9)-210+20s.$$
No piece of size below 30 contributes. For sizes 8 through 29
check width sums 10 through 20 by taking the constant-sum sections
of all boxes, up to translation, coordinate permutation and
reflection. These pieces lift, including in the complete mixed
case, as in the [smaller boxes](compact60.md). For each subset
meeting all levels use every unit edge, $j=3v-E$ with $E$ the
edge count, and at most six marks on sites of degree five.
Deleting an edge costs 68 and gains at most 40. A singleton
projection forces $j\ge2v+1$. The remaining cases with $j\ge21$
already fit with all six marks.

### Curve bounds

The [domain calculation](narrow62.py) gives the following bounds
in fifths. Use the heavy price only on the entire closed circle,
with the [centre convention](centres62.md) at 24 and 27 for
sum zero. At 28 allow a shorter 27-circle to be counted at its
own size if needed.

| Size | Light | Heavy | Largest single class |
|---:|---:|---:|---:|
| 23 | 0 | 14 | 40 |
| 24 | 24 | 54 | 46 |
| 25 | 64 | 88 | 51 |
| 26 | 110 | 128 | 57 |
| 27 | 162 | 246 | 64 |
| 28 | 226 | 246 | 70 |
| 37 | 1005 | | 113 |

Sizes through 22 cost zero. Use the same box test on every
intersection with three projection intervals in the actual
domains, now requiring at least 30 sites. Test the centre
condition again with the centre removed and the light price.
A full 23-circle has at most four marks by the same pivot and
tangent count. At 37 use the bound 150 before marks at $P=48$
for circles through size 32. For the complete mixed pair with
component sizes 11 through 14 use the [lifted strip](centres62.md)
with $V=N(N-5)/2$ and $j\le9+\lfloor(30V-90)/68\rfloor<4N$.
Even truncating each box at $V$ and adding six marks gives the
light bound. At 37 an entire complete pair is excluded by parity.

At 37 when the degree-five bound still exceeds 1005 use the
[pivot windows](pivots62.md). In each such case the occupied
ranks certify an entire path or split. Require the bound on the
degree-five sites of the induced graph. When one missing edge
could still exceed the price even with six marks, allow every
site as a possible pivot site and use the same windows. Further
deletions only lower that bound.

For several positive pieces use the two-class cutoffs 55, 60,
128 at sizes 27, 28, 37. With at least three classes subtract at
least $3\cdot22$ from the nominal budget by expansion. At 37 this
leaves at most 111 sites. For two pieces with total above the
single-class bound impose the sum of their expansion costs.
At 28 a total above 64 requires the full 28-circle, with at most
three marks. Elsewhere allow six marks in all. At sizes at most
26 a single class has fewer than 60 sites and two classes would
require at least 104 nominal triples.

### Packing

Include order 23 in the [nine-point calculation](centres62.md).
The only additional record passing $3T+B\ge27$ has $(T,B)=(8,4)$.
The conclusion about the central triple is unchanged. On each
decreasing prefix of $q$ secondaries, heavy first in ties, with
$b$ heavy rows and total size $H$, impose
$$ L(37,9q)+L(25,H-9q)+\binom b2\le9\binom q2 $$
with the balanced load $L$ of the [previous calculation](pivots62.md).
The first 21 rows suffice by disjointness of retained sites.
The total in fifths is at most $1005+388=1393$. This gives
$1393/5<125961/448$ with gap $5741/2240$.

## When $29\le a\le34$

Return to the [joint nominal and exclusive-pair comparisons](polyfan_rim.md)
at $P=48$. The ordinary piece limit and pair cutoff at 37 are
216 and 128, respectively, and at 29 they are 60 and 66.
Use the actual exceptions as in the [four-region comparison](pivots62.md).

| $a$ | Joint unmarked | Two mark allowances | Remaining rows | Total |
|---:|---:|---:|---:|---:|
| 29 | 312 | 18 | 49.5 | 379.5 |
| 30 | 336 | 18 | 31.5 | 385.5 |
| 31 | 342 | 18 | 0 | 360 |
| 32 | 366 | 18 | 0 | 384 |
| 33 | 384 | 48 | 0 | 432 |
| 34 | 384 | 48 | 0 | 432 |

The first four use demand $752616/1951$. At the last two
sizes every third row has at most 19 points, so use
[four per mark](opening60.md) with demand $432+12573/2962$.
The [second calculation](audit_narrow62.py) checks oriented
local patterns, samples pivot windows and replays both packings
using forward budgets.
