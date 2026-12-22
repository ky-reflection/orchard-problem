# Larger ovals in a full split at 41

Use the [frontier hypotheses](frontier60.md) with 61 originals,
591 triples, 57 ordinary lines and no higher line. Suppose all
41 smooth points on a primary cubic belong to a full oval of
order $N$ and one pseudoline path of length $b=41-N$. The
[cyclic chord calculation](ovalchords61.md), the
[small secondary test](companions61.md) and the
[large secondary test](intersections61.md) exclude $N\le26$.
Here we exclude $N\ge27$ for these split classes.

## Primary prices

Every mixed site uses the step of the oval, since both step
neighbours are immediate. At 27 and 28 nonclosure follows from
[restoration](oval41.md), so this is the only class and two
marks suffice by [flex spacing](gaps62.md). At larger orders
no further class can contribute. The path has at most 12 points
and at most 19 internal triples, below the 21-site minimum.
A second step cannot use the oval. This argument also covers a
short pseudoline set with fewer than four positions, for which
no mixed class has a triangle.

For secondary sizes at most 26 use the [column at 51](common61.md)
and the [balanced prefix test](small64.md#packing) with blocks
41 and 20, including the full-circle correction. In quarters
the total is at most $1304+182=1486$, below demand.

For secondary size $a=27,28,29$ use the
[column at $103/2$](intersections61.md#price-comparison). There
is no third contributing cubic. Upper bounds are in eighths.

| $N$ | Primary | Secondary | Sum |
|---:|---:|---:|---:|
| 27 | 2512 | 540 | 3052 |
| 28, 29 | 2368 | 656 | 3024 |
| At least 30 | 2094 | 792 | 2886 |

At both rates scan the full interval boxes, with six marks
unless the two-mark test applies. Below 100 sites the grid
width suffices. For several pieces use the total number of
available mixed sites, grid widths and six marks overall.

## Secondary prices

The number of intact primary triples outside the secondary is
at least 65 and 52 at oval sizes 27 and 28 respectively by the
[deletion result](oval41.md). At 29 each pseudoline point has
14 mixed triples. Removing $h$ path points and $9-h$ oval
points leaves at least $(12-h)(14-9+h)\ge42$ mixed triples.
Thus with $L=65,52,42$ respectively the secondary nominal
count satisfies
$$
 w\le591-L-\lceil(a(61-a)-57)/2\rceil .
$$
At 27 this gives $95,92,90$ for the three secondary sizes.
At 28 and 29 it excludes a full 29-circle.

Apply the [same model and pivot tests](intersections61.md) to
the large secondaries. Use 656 for individual pieces other
than a full 29-circle and 540 if $L=65$, testing all actual
lengths 27 through $a$ with their own relaxed nominal limits.
In this last case a circle of size 27 or more is impossible.
A shorter model through 26 fits by the [smaller prices](slope62.md).
For circles use both normalized sums when the order is divisible
by three and count candidate tangencies. For the full mixed
pair of order 14 test the lifted strip with the 63-site
truncation and chain sums through 37. Its price is at most 326.

Several pieces have at most 77 sites in one class, reduced to
70 without the full 29-circle. Indeed a smaller circle has at
most 70 sites and the noncircle maximum through 29 is 64.
Two classes have cutoffs 55, 64, 66 at the three sizes by the
[dense test](fan-labels-dense.md). Three classes leave at most
$126-57=69$ sites. For $L=65$ even 65 sites on a single class
require at least 96 triples by expansion and two or more classes
leave at most $95-38=57$ sites. Use the sum of grid prices on
partitions at 64, 70 and 77 with six marks overall. The
[arithmetic](tails61.py) gives least gap $309823/1024744$.
