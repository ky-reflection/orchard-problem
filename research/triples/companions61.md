# Companions of a full split on 41 of 61 points

Under the [frontier hypotheses](frontier60.md) take a violating set
with 591 triples, 57 ordinary lines and no higher line. Suppose
all 41 smooth originals of a primary cubic form a full split with
oval size $N=24,25,26$. Write $G$ for the number of triples among
the remaining 20 originals. The [cyclic chord calculation](ovalchords61.md)
gives $G\le2,7,9$ respectively. Here we exclude the case in which
every other integral cubic has at most 26 smooth originals. The
[large secondary test](intersections61.md) treats larger sizes.

Use the [column at 51](common61.md) with demand $32087745/86216$,
and measure all upper bounds in quarters. A piece with $v$ sites,
$j$ chains and $s$ retained marks costs at most
$24v-51(j-9)-168+17s$. Each positive piece needs at least 21
sites and each contributing curve at least 22 smooth originals.

| $N$ | Primary | All other curves | Sum |
|---:|---:|---:|---:|
| 24 | 1366 | 122 | 1488 |
| 25 | 1348 | 133 | 1481 |
| 26 | 1324 | 136 | 1460 |

The largest sum is 372 in ordinary units, below demand by
$15393/86216$.

## Piece prices

All the primary triples have the same mixed type by nonclosure.
There is only one possible step since every triple uses two
points of the full oval. With $x=41-N$ the eligible flex interval
has length $x-3<2N/3$. There is no occupied flex on the path.
Thus [two marks](gaps62.md) suffice. Scan the two lifted domains
for each length. For several pieces use the number of sites in
the entire domain and the usual [grid minimum](tiers61.md) for
each width.

Here are the caps on the other curves. The parenthesized value
is for a full circle of that size. By the [exterior triple
test](ovalchords61.md#secondary-circles) a full circle of size
23 or more is impossible, and a full 22 requires $N=26$.

| Size | Ordinary cap | With $G\le2$ |
|---:|---:|---:|
| 22 | 7 (21) | 7 |
| 23 | 28 | 28 |
| 24 | 49 | 49 |
| 25 | 94 | 94 |
| 26 | 129 | 122 |

Use the [previous table](common61.md#prices-and-small-secondaries)
except at 24 and in the last entry at 26. We will also need 17
at 23 in a specific four-curve case below. Smaller actual models
fit by the preceding bounds. For the special 23 the full 22 has
already been excluded.

For the new single-piece checks use the [projection intervals
and marks](pivots62.md) on actual paths and splits. For two
paths only a site with gap four on the repeated path can mark,
and we count distinct pivots on the other path. Three distinct
paths have no mark. Try both circle-with-path models. At 26
with $G\le2$ discard a path sum if more than two literal triples
survive every nine deletions. Inspect all subsets of a box whose
full price can exceed the target. All levels of each projection
of the piece must be met. Count induced edges, then marks on
degree-five sites. An extra missing edge costs 51 and creates
at most two more eligible sites. The bound on the number of
feasible marks can increase by at most two as well. For the
mixed pair use the [lifted width cutoff](common61.md) for orders
11 through 13.

For several positive pieces the [two-class limits](tiers61.md)
are 41, 41, 53 at 23, 24, 26. A single class has at most the
capacity on one fewer point unless it is the full circle, which
has been excluded. Three classes already use at least 120
internal triples. For the one exceptional partition at 26
with sizes 24 and 27, a 24-site positive piece cannot have
width 17. In the equality-width boxes there are no degree-five
sites, and the unmarked price is zero. Thus use at least 18
chains there.

## At most one full 22

Suppose $G\le9$. A full 22 must share nine originals with the
primary since after eight deletions at least twelve triples
survive. Normalize the sum to zero. Enumerate nine deletions
leaving at most nine triples and with rank sum zero modulo 22
by the [divisor condition](nine.md#the-sum-at-a-complete-intersection).
There are 60 possibilities. If $b$ triples survive, any second
full 22 shares at least $b+8-9=b-1$ of them
since at least eight survive on the second circle. In each of the
60 cases every $b-1$ surviving triples use more than nine distinct
points. This contradicts Bézout.

## Four positive curves outside the primary

Suppose $G\le2$ and there are secondary sizes $24,23,23,23$.
Their [balanced load](small64.md#packing) on blocks of sizes
41 and 20 is at least $L(41,36)+L(20,57)=54$, with strict
increase if fewer than 36 incidences are on the primary. Thus
each meets the primary in nine points. These four nine-sets
are disjoint by equality on the primary block. Moreover every
two secondaries meet in nine points, all exterior to the primary.

At 23 use the 17-quarter bound as follows. The only omitted
models in that box test are a split of path length eight and
the reflected path sums 32 and 33. In the split, every nine
deletions leaving at most two mixed triples remove an even
number of path points. This contradicts the component parity
of a complete cubic intersection.

On the path let $H$ be the nine common ranks with the primary
and $Y$ the complement. For sums $t=32,33$ respectively there
are four and one choices of $H$ leaving at most two literal
triples. Each leaves exactly two, accounting for all of $G$.
The nine common ranks $U$ with another 23 belong to $Y$ and
contain both triples, since that other 23 also has both if it
too is one of these omitted path models. It suffices to assume
all three are omitted models, since otherwise at least one
already fits 17. The step order must divide
$$
 \gcd\left(\sum H-3t,\ \sum U-3t\right).
$$
This gcd is always nonzero and either at most 23 or forces
more than two triples in $Y$ even using the gcd as modulus.
An actual path with all 23 ranks on it has order greater than
23. This proves the required saving on at least one curve.

Use the balanced comparison on every decreasing prefix,
charging at most one full 22 in the last row and using the
four-curve saving in the first. The [checker](companions61.py)
obtains the displayed totals. Its deletion search branches on
the first point removed in decreasing residual degree, pruning
only if the sum of the largest remaining degrees cannot cover
enough triples.
