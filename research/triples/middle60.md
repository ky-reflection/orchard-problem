# The middle populations at 69 through 71

Use the geometric hypotheses and prices in [the 60–71 calculation](frontier60.md).
The following rows close the middle ranges at 69, 70 and 71. The
extension to 68 uses a [separate corner test](corner68.md). The [extra tests at 70](even70.md)
use parity and the intersection of the two largest cubics.

At $P=48$ and $\lambda=3/2$ write $D=6v-12j+66$ for the
unmarked allowance of a piece. The primary column below bounds
the sum of the positive $D$ on a largest integral cubic. Add nine
for its marks, once per cubic, except at $(70,49)$ where we add six.
The secondary column includes marks. At $(70,49)$ and $(70,50)$
the entries bound the joint total, allowing compensation between
the two columns and marks. The gap is demand minus the total.

| $n$ | $m$ | Primary | Secondary | Gap |
|---:|---:|---:|---:|---:|
| 69 | 51 | 750 | 63 | 117/22 |
| 69 | 52 | 762 | 45 | 249/22 |
| 69 | 53 | 780 | 33 | 117/22 |
| 69 | 54 | 786 | 22.5 | 108/11 |
| 69 | 55 | 798 | 12 | 183/22 |
| 70 | 49 | 672 | 93 | 72/77 |
| 70 | 50 | 672 | 87 | 303/77 |
| 70 | 51 | 684 | 75 | 303/77 |
| 70 | 52 | 696 | 63 | 303/77 |
| 70 | 53 | 714 | 45 | 303/77 |
| 70 | 54 | 726 | 33 | 303/77 |
| 70 | 55 | 738 | 22.5 | 375/154 |
| 71 | 51 | 744 | 93 | 227/154 |
| 71 | 52 | 762 | 75 | 227/154 |
| 71 | 53 | 768 | 63 | 1151/154 |
| 71 | 54 | 792 | 45 | 227/154 |
| 71 | 55 | 804 | 33 | 227/154 |
| 71 | 56 | 810 | 22.5 | 460/77 |

The [integer check](middle60.py) uses the [class calculation](threshold-75.md#the-class-calculation)
and [dense class tests](fan-labels-dense.md). Use the ordinary cut
budget with $w=0$ except at $(70,55)$ and $(71,56)$ where $k=15$
and $w=96,117$ respectively.
The [loss check](deep_cut_base.py) repeats the two rectangles,
outlier and hole inequalities of [the loss argument](deep-cut.md)
at $(M,H,s)=(19,52,1),(20,53,1)$ respectively. Here $3k\le m<4k+14$.
The check enumerates
all outlier counts directly and uses $u\ge4$ in the restoration step.
The complete-pair alternative is checked separately in every row.

For secondary curves apply the [packing argument](threshold-72.md)
with the marked prices from [the smaller boxes](frontier60.md).
Every contributing row has size at least 22 and at most $k+9$.
If there are at least two, every size is at most $k+5$.
For $r$ rows with total size $22r+z$, sum the balanced unordered
pair counts at loads $9r$ on $m$ originals and $13r+z$ on $k$.
Moving load from inside to outside cannot lower the sum since
$9k\le13m$. The total is at most $9\binom r2$. The check maximizes
the prices by a partition of $z$ at each feasible $r$. Sort the
sizes in decreasing order. Apply the same test to every prefix
by keeping the last size and accumulated excess in the state. The first
impossible count excludes larger families by taking a subfamily.

## Sharing the available chords of a segment

Use the [segment test](segment.md) at length 51 for $n=69,70$
and length 52 for $n=71$ when the population reaches that length.
This bounds the length of a path carrying an AAA class. Keep the
same tests for zero and multiple literal sums. For a single sum
write $s=S+1$, $\sigma=S+C$, $C+D=S$, $C\le D$ after reflection.
Keep the smooth outsiders and tangents separate as in that test.

Among the $k=n-m$ outsiders, suppose $r$ use both low and high
marks in **separate** compact intervals. Each of the others
has at most $\max(\lfloor(2D+1)/5\rfloor,\lfloor(s+18)/5\rfloor)$
marks. For the $r$ points we retain the old total bound
$r\lfloor(s+9)/4\rfloor$ and also use the following one.

Take $c=C$ for the low list, $c=D$ for the reflected high list.
Write $g=P-S$ for the excess of the real period over the segment.
In each list all candidate pairs are $0\le i<j$ with $i+j<c$.
Sort the three lifts
$$ i,\ j,\ c-g-i-j $$
as $x<y<z$. By the [order of the traces](segment.md#separate-compact-intervals),
the marks of one list at one exterior point increase strictly in
**all three** coordinates $(x,-y,z)$. The reflection on the high
side also reverses the order of traversal. The lifts for every
point use the same period. This last fact allows comparison across
pencils without identifying their directions.

Only the integer part $h$ of a nonintegral $g$ affects these
comparisons. Double the integer indices and use
$2(c-h-i-j)-1$ for the remaining slot. If $g$ is integral,
the single-lift condition gives $g>D$, so that slot is always
negative. All $g\ge D$ yield the same comparisons as $h=D$.
Thus $h=0,\ldots,D$ suffices.

Give each pair level one plus the maximum level of a strict
predecessor, with empty maximum zero. Any one pencil uses at
most one pair per level. A pair can occur at most once in all
the pencils together, since its line must be an exact triple.
For each level of cardinality $b$ we can therefore use at most
$\min(b,r)$ marks. Sum over both lists, take the smaller of this
and the old total bound, add the other $k-r$ allowances and
maximize over $h,r$. The two lists use disjoint sets of pairs.
This calculation is only needed when the earlier single-sum
comparison does not already exclude the case.

At $(71,51)$ we only need to exclude a full path with a literal
AAA sum from 72 to 78 inclusive. For a sum $t$ in this range try
each possible finite order through $\max(t,150-t)$, starting at
the [closed-grid lower bound](pencil-grid.md#a-finite-closed-grid).
Count all triples at sums congruent to $t$ and use the grid chord
bound. A larger order or infinite order gives the single-sum case
above. All shorter paths use the padded model at 50. This restriction
on the full path is used only for its single-piece price.

## The oval and the two ends of a list

In a nonclosed split use the [root slope inequalities](deep_cut_split_slope.md).
The inequalities (1) there use the full grid and apply to two
pseudoline paths of combined size $x$ as well. Use (2) only for
one path. In both cases enumerate $p,q,d$ including the elementary
conditions and use the largest remaining $p+q$ in the
[split pair budget](fan-labels-dense.md#two-classes-involving-a-split).
When $p=0$ impose only the elementary conditions.

At $(71,51)$ consider one split with $N+x=51$ and $28\le N\le31$.
The restoration test excludes the closed grids. There are no other
smooth originals on this cubic. Call a pencil large if it supplies
at least 16 exact chords. The slope tests leave only the following
possibilities, each with exactly 16.

| $N$ | $(p,q,d)$ | Upper count of large pencils by parity |
|---:|---|---|
| 28 | $(9,7,2)$ | 0, 0 |
| 29 | $(9,7,0),(9,7,1)$ | 4 |
| 30 | $(9,7,0),(8,8,1),(8,8,2)$ | 6, 10 |
| 31 | $(8,8,1),(8,8,2)$ | 8 |

Here is the [endpoint enumeration](oval_ends.py). Index the unoccupied
positions of the pseudoline grid by $0,\ldots,H-1$ with $H=N-x$.
Orient the pencil traversal so the pseudoline parameter increases.
The two oval traces move oppositely. For the $q-1$ gaps let $a,b$
be the positive pseudoline and oval increments. Put
$$ A=\sum a,\qquad V=\sum(a+2b),\qquad J=\max a . $$
The advancing oval root and the retreating one start together at the
first fold and meet again at the second. Their arcs cover the oval
once. The sum of the two distances from the first fold to the first
mark along these arcs is an integer $i$, since it is the oriented
separation of the two marked grid points. Define $j$ at the last
mark from the other fold. Then
$$ i+V+j=N . $$
Zero means a tangent, necessarily a mixed mark. At an interior
mark the remaining pseudoline point must be unoccupied by exactness.
The whole pseudoline trace between the first and last marks uses
$A+1$ grid positions, disjoint from the $\max(2p,3p-6)$ positions
reserved by the pseudoline intervals.

Cut at a pseudoline point of a $PP$ mark. In this order the unoccupied
positions are consecutive and the oval interval trace misses the cut.
Since $q>d$, the first and last pseudoline indices lift to
$L,H-1-R$ with $-J\le L,R<H$. Indeed only a mixed endpoint can
extend past the unoccupied interval, and the next mark is then
inside it. Thus $L+R=H-1-A$, with $L<0$ exactly when $i=0$
and $R<0$ exactly when $j=0$. The number of negative ends is $d$.

Each primitive ratio $a:b$ can be used twice, with arbitrary positive
integer multiples. The enumeration stores the gap count, $A,V,J$.
It discards a partial list only if even the minimum remaining travel
of three per gap exceeds $N$. For each surviving choice enumerate
$L,R,i,j$ above. With the fixed grid sum $\sigma$, an end of
separation $e$ at pseudoline index $z$ uses oval indices $u,u+e$
where $2u=\sigma-z-e\bmod N$. Translation of the oval origin leaves
only $\gcd(2,N)$ choices for $\sigma$. An endpoint record determines
the exact line, including at a tangency where it uses the pseudoline
original and the single oval original. Two distinct exterior originals
cannot use it. Bound the number of large pencils by the smaller
inventory of first and last records. If every surviving type requires
a tangent, also use the total number of distinct tangent records.

With $b$ the resulting bound there are at most $300+b$ exact chords
from the twenty outsiders. In every case
$$\binom{51}2-3\lfloor(Nx-x+1)/2\rfloor+20\cdot32-67>3(300+b),$$
contradicting the split pair budget. The omitted splits are therefore
impossible before any piece or class is priced.

## Pricing the two largest contributing classes together

The inputs to the dense check are as follows. $A$ is the class
size cap, $S$ the comparison threshold for a pair and $M$ the
unmarked piece cap. The last column is used only for exceptions
to the pair test.

| $n$ | $m$ | $A$ | $S$ | $M$ | Exceptional upper bill |
|---:|---:|---:|---:|---:|---:|
|69|51|242|224|750||
|69|52|242|236|762||
|69|53|242|246|762||
|69|54|242|246|762||
|69|55|242|245|792||
|70|49|221|222|672||
|70|50|224|226|672||
|70|51|228|228|684||
|70|52|228|226|696|696|
|70|53|231|228|714|714|
|70|54|231|230|726|726|
|70|55|235|230|738|738|
|71|51|242|224|744||
|71|52|242|236|762||
|71|53|242|246|762||
|71|54|245|246|762|792|
|71|55|245|248|792|804|
|71|56|245|245|810|810|

Omit nonpositive unmarked pieces before comparing classes. A
contributing class has at least 24 vertices and consumes at least
44 internal triples. If the largest two sizes sum to at most $S$,
all pairs pass the test and the ordinary class calculation applies.
The [dense enumeration](fan_labels_dense_audit.py) covers all the
comparisons in the earlier argument. In the rows with a target, allow
exceptions only for two literal sums on two paths and for a split
with one of its listed companions. Every such comparison with
capacity sum above $S$ which survives the geometric tests must
pass the following [additional calculation](pair_profile.py).

Suppose these are the two largest positive classes. Consider both
orders of their capacities $v,w$. If either is below 24, the case
cannot occur. For a largest class of actual size $a\le v$ cap
every subsequent class by $\min(a,w)$. Spend $a+r(a)+3$ internal
triples and maximize the rest by the same unbounded knapsack as
before, with no further pair constraints. Here $r(a)$ is the
ordinary lower bound on the number of labels. For the largest
class use the piece fee
$$ \max(12r(b)-66,6b-M') $$
at piece size $b$, minimized in sum over partitions of $a$.
Start with $M'=M$. If the bill is too large, find an affordable
multiple of six and check the corresponding piece inequality
on the actual model by [connected projection intervals](fan-labels-boxes.md).
For paths use both actual lengths, the multiplicity and the
literal sum of that class. For a split use both parities at its
actual grid and path lengths. A split companion may have only a
size cap, in which case retain $M$ when it is the largest.
This avoids combining the largest possible piece on one support
with a companion available only on a different support.

Eight comparisons at $(71,55)$ need a further observation. The
paths have lengths 31 and 24 and exhaust the smooth population.
The classes have multiplicities 1 and 3 on the second path and
sums $i,j$. Another step has only the four endpoints available.
For the same step, test all sums $t$ with each multiplicity
$p=0,1,2,3$. By the [determinant argument](fan-labels-dense.md#a-necessary-relation)
either $2(t-i)+(p-1)(i-j)=0$ or its absolute value is at least
the closed-grid order bound. At zero determinant use the same
overlap test for even $p$. Outside the two specified classes
every surviving model has fewer than 24 sites. Thus only one
further class can be charged after the largest.

### The full two-path test at 56

At $m=56$ a uniform piece cap of 810 suffices. All AAA models
fit at length 51, and AAB models using at most 55 originals
fit after padding to 55. Among full AAB models there are 23 sums
where the interval check needs help. Assume such a sum $t$ on
paths of sizes $x,y$ with $x+y=56$. For every possible nominal
triple of a different multiplicity use the two-path determinant
and defect test against $t$. This includes endpoints and short
gaps. The test only uses the collinear relation of the second
triple, so it applies even when no second class occurs. All such
possibilities fail.

The only remaining nominal triples have multiplicity one.
Try each order $h$ from $\max(x,y)+1$ to $2x+y$, the last
also representing all larger orders and infinite order. The
[full-support restriction](fan-labels-dense.md#two-classes-of-type-aab)
excludes a smaller order. Count twice the nominal triples through
each pivot $z$ at all sums congruent to $t$ modulo $h$, obtaining
$b_z$. The ordered internal defect requirement
$$ \sum_z \max(0,2m-n-1-b_z)\le 2f $$
fails in each case. This proves the cap before the two-largest
class comparison.

## Verification

Run the commands in [the range check](frontier60.md#replay).
The [second chord check](audit_middle60.py) peels minimal elements
in 519 orders, enumerates gap multisets by their travel instead
of primitive ratios and reconstructs endpoints directly from oval
pairs. It uses the same elementary and slope inequalities. The
comparison with each demand uses exact fractions. The code
checks the arithmetic consequences of the projection and incidence
arguments. Those arguments, including slope monotonicity, require
mathematical review and have not been formalized in Lean.
