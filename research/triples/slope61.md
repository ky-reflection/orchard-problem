# A largest population of 38 at 61

Under the [frontier hypotheses](frontier60.md) the largest smooth
population at 61 cannot be 38. A violation would have 591 triples
and 57 ordinary lines, with no other lines through two or more
originals. The [transferred offer](turn61.md) gives two more
[integer columns](slope61.csv) with four units per retained mark.

| $P$ | Demand | Primary ceiling | Used when the second size is |
|---:|---:|---:|---|
| $272/5$ | $4113888/14765$ | $1144/5$ | at most 28 |
| $253/5$ | $4368229/11625$ | $1296/5$ | at least 30 |

Use the [small-piece test at four per mark](opening60.md) and
the [stronger test at the first price](narrow62.md). Thus positive
pieces require 30 and 21 sites respectively. At the second price a
piece with 21 sites needs at least 17 chains by the occupation and
degree test in [the earlier comparison](cross61.py), whenever its
signed amount is positive.

## Primary and smaller rows

The nominal limit is $\lfloor1095/6\rfloor=182$. For the primary,
apply the [interval and pivot tests](narrow62.md) at both prices.
Include induced degrees and allow all sites as pivots after losing
an edge if this could exceed the target. The largest noncircle
domain has 120 sites. A circle has at most 32 points and costs
at most 150 before marks at $P=48$. For a complete pair the
[oval prices](oval68.md) before marks at 54 and 50 are at most
192 and 228 respectively. All these ceilings suffice.

For several contributing pieces outside complete pairs take the
[cutoff](exclusive68.py) 137 on the sum of the two largest class
sizes. Three or more classes also have total size at most 137,
since expansion costs at least 19 extra triples per class. For
two pieces totalling more than 120 sites apply expansion to each.
Sum the grid prices and add 24. This gives the same primary
ceilings as for one piece.

When the other populations are at most 28, use the
[table in fifths](narrow62.md) for these sizes. The nominal
budgets at 61 are no larger. Use its same choice of heavy rows,
including the option to use a heavy 27 in place of 28.
For a decreasing prefix of $q$ rows of total size $h$ with $b$
heavy rows the necessary inequality is
$$
 F(38,9q)+F(23,h-9q)+\binom b2\le9\binom q2,
 \qquad F(x,y)=\sum_{i=0}^{y-1}\lfloor i/x\rfloor .
$$
Indeed $9\cdot23<14\cdot38$ and heavy rows share at most eight
points by the [centre argument](centres62.md). This gives at most
246 fifths in total on these rows, so the bill is at most 278.

For second size 29 use the earlier $P=48$ with $3/2$ per mark.
The joint unmarked bound is 336. A third curve reaches at most
21 by inclusion-exclusion, so $336+18<2997443/8348$ suffices.

## The second slope

For second size $a\ge30$ no third curve reaches 21. Apply the
[joint budgets and exclusive degrees](turn61.md) with primary
ordinary piece limit 222, testing exceptional sums at lengths
37 and 38. At 32 use limit 102 and test lengths 31 and 32.
Use the same two-class cutoffs as in the previous comparison,
and 66 at 29. With $k$ common points, $x=38-k,y=a-k,z=23-a+k$
require
$$
 6(u+w)\le1095+k(3a-2k-1),\qquad
 2(d+e)\le37x+(a-1)y+57-(x-z)y .
$$
Here $u,w$ count nominal triples and $d,e$ are the degrees
summed over the two exclusive sets. For a whole unmarked cap
$b$ at 48 the conversion at the second price is
$24+b-13W(b)/20$ with the [grid loss](turn61.md) $W$.
This expression is increasing on the tested multiples of six.

### Further bounds at 32

Now $k=9$ and $d+e\le588$. The following caps use the actual
secondary degree $e$.

| Condition | Nominal limit | Secondary ceiling |
|---|---:|---:|
| $e\le231$ | 122 | 116.5 |
| $e<300$ | 144 | 122.5 |
| unrestricted | 155 | 145.1 |

The first two nominal limits follow from $3w\le e+9\cdot15$.
Use the grid conversion through unmarked limits 102 and 108
respectively for a single piece. At the first limit, the only
noncircle exceptions above 102 with $e\le231$ are rank sums
43 and 50 and the split with path 11 and oval 21. Test these
with the pivot windows, and test all domains for the second
limit. The largest circle orders allowed are 28 and 30 with
unmarked prices at most 66 and 108. For a complete pair
interpolate the unmarked bounds 93 and 92 at 50 and 51 and add
24, obtaining at most 116.4. For several pieces as on the
primary use single class sizes 78 and 85, two-class cutoff 87.

For the unrestricted row, without a full circle class the
unmarked piece limit is 126. The class calculation with circle
limit 31, cutoff 87 and budget 155 gives a whole cap of 132,
sufficient by conversion. For a piece on the 32-circle normalize
the sum to zero and allow at most three marks by the
[pivot and tangent count](centres62.md). For $v\ge60$ lower
bound the width by the least sum of projection lengths enclosing
at least $v$ sites, truncated at 50. For smaller pieces use the
grid bound. A single piece costs at most 145.1. For two pieces
totalling over 87 sites they must be in one class. Use the
circle widths and the same three marks for the full circle,
with total size at most 100. For two pieces through 87 sites,
or at least three pieces through 100 sites, the grid prices with
all six marks suffice. Three distinct classes cost at least
57 extra triples as before.

The [integer comparison](slope61.py) gives bills 356.15, 373.5,
375.7 at 30, 31, 32. The least gap is $1433/23250$.
The [alternate calculation](audit_slope61.py) uses oriented
corners, peeling instead of interval masks for the pivot tests,
and the full list of budgets before pruning. Both use the same
geometric reductions.
