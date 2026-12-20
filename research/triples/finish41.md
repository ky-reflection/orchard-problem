# Remaining classes at 41 of 61

Work under the [frontier hypotheses](frontier60.md) with 591 triples,
57 ordinary lines, no high line and largest smooth population 41.
We exclude this population. The [full splits](tails61.md) are
already excluded, as are [central sums](shortarc61.md) on a full
path. A complete pair of circles with the same step occupies both
real components and has even size, so cannot occur here.

## Two prices

For second size through 26 use the [price at 51](common61.md)
and the [packing result](tails61.md). In quarters the primary
ceiling below is 1304, with at most 182 more from the other curves.
For second size $a=27,28,29$ there is no third contributing cubic
by Bézout. Use the [price at $103/2$](intersections61.md) in eighths,
$48v-103(j-9)-336+48s$ on a piece with $v$ sites, $j$ chains and
$s$ marks, with at most six marks per cubic.

Let $R$ count the primary triples left after deleting the common
originals. We use these sufficient bounds in eighths.

| Minimum $R$ | Primary | Secondary | Total |
|---:|---:|---:|---:|
| 0 | 2260 | 792 | 3052 |
| 34 | 2396 | 656 | 3052 |
| 55 | 2472 | 576 | 3048 |

The [secondary comparison](tails61.md#secondary-prices) gives
the first two rows, since $R\ge34$ excludes a full 29-circle.
For $R\ge55$ there are at most
$591-55-\lceil(a(61-a)-57)/2\rceil=105,102,100$ internal
secondary triples respectively. No circle of size at least 27
is possible. Apply the same boxes to actual sizes 27 through $a$
with their own relaxed limits. Shorter models, three distinct
paths and the complete pair already fit by the earlier tests.
Several pieces have at most 66 sites in total by the noncircle
and two-class bounds, since three classes leave at most $105-57$.
The grid price with six marks fits 576.

## Primary intervals

Use the [projection and degree checks](intersections61.md#price-comparison)
on the actual path, split and repeated two-path models at lengths
36 through 41. Reflect the sums and at length 41 keep path sums
only through 54. A split of length 40 with 16 or 17 pseudoline
positions allows two marks by the [interior flex test](gaps62.md).
Indeed the **selection** of 40 has at most
$591-\lceil(40\cdot21-57)/2\rceil=199$ triples regardless of
the extra point. The mixed count plus the least path count over
all residues exceeds this bound, and the flex interval spans
less than two thirds of the period. Allow six marks before the
pivot tests elsewhere.

The shorter domains fit below 100 sites by padding, as do two
separate paths with a pseudoline circle. A single circle has order
at most 32 and at most 100 sites. Three distinct paths give at
most 102 sites by counting sums in three intervals of total
length 35 after removing endpoints. For one repeated path with
a pseudoline circle use the triangle with 20 path positions,
allowing all six marks. The grid price alone fits 2260 through
106 sites. Missing edges cannot help since each adds one chain
and can expose at most two further marks.

For each larger domain take the first applicable row of the
table that bounds the single-piece price and also permits its
whole domain size. The size limits are 128, 136, 139 respectively.
For each row requiring positive $R$ apply the [nine-deletion
test](deletion64.md) to the mandatory triples in the model.
These use the literal sum on a path or two paths, and all the
mixed triples on a split. Thus the same row is available for
several pieces belonging to just this class.

## More than one positive piece

The grid width is $\lceil\sqrt{12v-3}\rceil$, raised to 18 at
21. The interval scan gives the following additional lower bounds.

| Sites at least | 100 | 103 | 108 | 112 | 115 |
|---:|---:|---:|---:|---:|---:|
| Chains at least | 35 | 36 | 37 | 38 | 39 |

Each part has at least 21 sites. Use the [dense
comparison](fan-labels-dense.md) with the exclusions above.
The single-class maximum is 139. Two distinct contributing
classes have at most 132 sites combined. In that check:

* A closed coset of size $H$ containing $L$ selected originals
  forces at least $H(H-3)/6-(H-L)\lfloor(H-1)/2\rfloor$
  triples on them. Omit it when the rounded-down bound exceeds
  the nominal limit 209.
* For two sums on a common path count triples modulo each
  candidate order on **all** its ranks. Raise the separation
  until at least one residue has at most 209 triples. Only test
  pairs of sums with at least 21 eligible sites apiece.
* Every split exception above 132 has fewer than 21 sites in
  the other class.

For at least three classes the expansion loss of at least 19
each gives at most $209-57=152$ sites. For three or more pieces
partition up to 152 sites, using the widths above and six marks
overall. This fits 2260. Two pieces in one class fit the three
respective prices at the domain size limits. For two pieces
from different classes, up to 132 sites, only sizes 24 and 107
can exceed 2260. They fit 2396 and require at least 190 internal
triples by separate expansion. Delete any nine originals.
At most $9\cdot32/2$ triples meet both sides of this cut and
at most $\binom92/3$ lie entirely in the deletion, giving
$R\ge190-144-12=34$ as required.

At 51 convert the single-piece ceiling directly over the grid
and mark counts and price the partitions again. The
[main check](finish41.py) gives positive gaps $58501/86216$
and $309823/1024744$. The [replay](audit_finish41.py) uses
alternative pivot windows, a second deletion recursion and
forward partitions. The geometric assumptions are unchanged.
