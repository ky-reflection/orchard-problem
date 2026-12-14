# Flex marks at 46 and a nine-point intersection

Use the [60–71 hypotheses and price convention](frontier60.md).
Write $m=46$ for the primary size and $a$ for the largest secondary
size, with zero allowed. Sizes count smooth originals. Use
$\lambda=3/2$ throughout. At $P=48$ write $D=6v-12j+66$ for
the unmarked allowance of a connected piece. At $P=50$ subtract
$(j-9)/2$. The ordinary upper bound adds nine per cubic for marks.

## The last pair at 66

Here $k=20$ and the [local demand](polyfan_rim.md) at $P=48$
is 622. For $a\le27$ the [balanced packing](middle60.md)
calculation gives at most 63 in total on secondaries, against a
marked primary cap of 549. For $a=28$ the
[exclusive calculation](polyfan_rim.md) gives at most 618 including
marks. The only larger size is $a=29$, and then every third set has
size at most $66-46-29+27=18$.

For this pair the intersection is nine. Write $u,w$ for the nominal
triple counts of the primary and secondary. By the
[joint budget](threshold-72.md#splitting-the-primary-count)
$$6(u+w)\le1590+27\cdot20+72=6\cdot367,$$
with $u\le265$ and $w\le126$. The complete mixed pairs are excluded
by the existing full-grid test. With the
[exception lists](exclusive68.py) the following table gives the
maximum allowed unmarked totals. The last column is the cap when
each piece is at least six below the displayed total.

| Size | Nominal ceiling | Circle ceiling | Two-class size | Total | Without peak piece |
|---:|---:|---:|---:|---:|---:|
| 46 | 265 | 34 | 195 | 540 | 534 |
| 46 | 241 | 34 | 195 | 522 | 516 |
| 29 | 125 | 28 | 66 | 72 | 66 |
| 29 | 126 | 29 | 66 | 84 | — |

The [forward check](audit_exclusive68.py) repeats the class
partitions. In particular any total in the first three rows
attaining the peak needs a single piece attaining it. All unmarked
amounts here are multiples of six.

### The primary at the peak

Use the [four-mark argument](even70.md#four-marks-in-the-most-expensive-case-at-49).
At 540 the only possible models are a full AAA path of literal sum
$t=66,67,68,69$ or a split with oval size and path length
$(N,l)=(26,20),(27,19)$. At 522 under $u\le241$ the only possibility
is $(29,17)$. All use the entire support. The consecutive lists of
five at the pivot $z$ and seven at $e$ force the model's unsigned
step, since each component has at most one exceptional closing gap.
A closed size-46 circle is excluded. Each mark has $z+2e=\kappa$
and a [flex in a unit gap at the pivot](polyfan_flex.md#the-flex-attached-to-a-mark).

* On a split the pivot lies on the pseudoline by the component law.
  The five positions give $2\le z\le l-3$. The interval $[1,l-2]$
  has length $l-3<2N/3$, too short to contain three flexes.
* On a full path in step coordinates, $t/3$ is a flex. A mark
  attached there requires $|3z-t|\le3$, $3\le e\le42$ and
  $|z-e|\ge3$ by the distinct supports of the mark. In these ranges
  $0<|z+2e-t|<46$, impossible even modulo a finite step order,
  which is at least 46.

There are at most two marks per flex, hence at most four on the
whole primary in each peak case.

### The secondary at 72

Assume $w\le125$. The only candidate supports for 72 are the
full path of sum 42 and the split $(18,11)$. Intersect each model
with three coordinate intervals. Write $V$ for the number of sites
and $J$ for the width sum. The grid bound forces $V\ge51$ for
$6V-12J+66\ge72$. The [extreme-row deletion](marks66.py) and
[interval mask replay](audit_exclusive68.py) each find just one
box per model, with $(V,J)=(55,27)$. Equality forces all sites
and every unit edge, since losing any edge adds a chain. No other
piece can add a charge. It would need at least 19 sites, but the
class has at most 61 sites and two classes together have at most 66.

After [ear payments](polyfan_flex.md) only the four degree-five
vertices can carry marks. In the path model the marked triple has
partners $e-2,e+2$ besides the pivot. Enumerating gaps of four
in these vertices gives the four possible pivots $4,6,22,24$,
each once. The first two would need flexes in $[3,7]$ and the last
two in $[21,25]$. Each interval contains at most one flex, since
the real period exceeds 28 steps or the component is noncompact.
To use both pivots in a pair requires the common endpoint of their
unit neighbourhoods, 5 or 23. Neither is a flex since
$|3z-42|=27$ there, below the minimum order 29.
On the split the pseudoline pivots are 4 and 6. The same interval
$[3,7]$ has length less than $18/3$, so at most two marks can use
its one possible flex. Both models therefore cost at most two
extra marks.

For $w<126$ the marked totals are bounded by
$\max(540+6,534+9)+\max(72+3,66+9)=621$.
For $w=126$ use $u\le241$ to get
$\max(522+6,516+9)+84+9=621$. This closes $(66,46)$.

## Partial result at 68

The [range comparison](frontier60.py) excludes $a\le23$ and
$a=28$, and the [joint comparison](polyfan_rim.md) excludes 29.
For 26 and 27 use [the following arithmetic](circle68.py) at
$P=50$, whose demand is $352287/608>579$.

### Primary bound of 525

The nominal ceiling is 264 and the circle ceiling is 35. The class
test again gives at most 540 at $P=48$, with at most 534 if there
is no peak piece. At 540 the same four-mark argument applies, so
use the unmarked 50-column bound 519 plus six. Otherwise take only
pieces positive before marks at 50. If their sum of $j-9$ is at
least 36, their total is at most $534-18$ before marks. For a sum
at most 35 an unbounded knapsack with weights $j-9$ and gains
$6\lfloor(j^2+3)/12\rfloor-12j+66$ for $10\le j\le44$ gives at
most 504 by the grid bound. In both cases add nine once.

For $a=27$ all other secondaries have size at most 22 and cost
zero in this column. The size-27 bound of 54 therefore suffices.

### Forcing two full circles at 26

For $a=26$ all other secondaries have size at most 23. At most
four have size 23. Otherwise six rows of total size 141 have
inside load at most 54. Even the minimum balanced pair count
on the two sides is $8+129>9\binom62$.
The coarse marked prices for sizes 26 and 23 are 38 and 6.

A line with at least four originals would leave at least 100
unused in the [high-line allowance](polyfan_split.md#the-high-line-allowance).
Indeed repeat the [reducible check](polyfan_side.py) at the selected
rim column with the allowance per line decreased by 100, retaining
the same positive capacity and checking every $4\le r\le13$ and
$8\le v\le\lfloor r(89-r)/2\rfloor$. The smaller allowance stays
positive even if no piece is assigned. Thus $525+38+4\cdot6=587$
cannot meet the demand in the presence of such a line.

If no contributing class uses a single circle of the entire size,
the respective bounds improve to 30 and 4. To verify them omit
just that circle and handle complete mixed pairs separately in
the [interval scan](polyfan_flex_boxes.py). The latter have zero
unmarked price at 26 and are impossible at 23. One class has at
most 51 or 35 sites, respectively, and the two-class limits are
49 and 34. Three contributing classes would spend at least
$3(19+15+3)$ triples, above the all-smooth bound. Thus at most
two pieces need be combined. For $D=0$ and width sum at most 18
one can cap the extra cost at six. If the actual $j$ is larger
than the width sum, the strict loss in $D$ already suffices.
Otherwise apply the [zero-cost argument](polyfan_flex.md#a-useful-zero-cost-test).
Without degree two there are at most four degree-five vertices.
With degree two retain the ear surplus, at least four also at
$p=12.5$, and pay for all six marks directly.

Since $30+4\cdot6=38+4\cdot4=54$, a violation needs both a full
size-26 circle and a full size-23 circle. Each closes by its
contributing triple. They share at least $26+23-22-2\cdot9=9$
points outside the primary, hence exactly nine in total by Bézout.

### Incompatible completions

For a closed circle of size $s=23,26$, translate the cyclic labels
to give collinear sum zero, using $\gcd(3,s)=1$. In a nine-subset
let $T$ count distinct unordered triples of sum zero and $B$ count
unordered pairs of the form $\{x,-2x\}$ with $x\ne0$. No pair is
counted twice since $3x=0$ has only the zero solution. Enumerating
all nine-subsets gives maximum $3T+2B$ equal to 32 and 33 respectively.

On the common set $T$ is the same for both curves. Of its 36 pairs,
$36-3T$ have no third point in the set. Each such pair must be a
tangent pair on at least one circle. Otherwise its two completions
are distinct originals outside the intersection, giving a forbidden
four-point line. But adding the two enumerated inequalities gives
$B_1+B_2<36-3T$, a contradiction.

This leaves $a\in\{24,25,30,31\}$. The argument gives no full
exclusion of $(68,46)$. All calculations here retain the geometric
assumptions of the range calculation and have no Lean reduction.
