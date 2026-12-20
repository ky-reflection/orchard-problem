# Remaining classes at 42 of 61

Assume the [frontier hypotheses](frontier60.md), with 591
triples, 57 ordinary lines, no higher line and largest smooth
population 42. We exclude this population.

The [oval disk and path calculations](disk42.md) exclude all
42-point splits, including the mixed pair of complete circles,
and path sums 54 through 69 on 42 ranks. The [spare tests](spare41.md)
exclude splits on 41 positions and path sums 56 through 64 on
41 ranks. The reflected sum 55 on 41 ranks leaves at most three
triples among the 20 remaining originals.

## Secondary prices

If the second size is at most 26, take the [column at 51](common61.md).
With blocks 42 and 19 the decreasing prefix test gives 153
quarters for the secondaries, including the full-circle correction.
Use 1335 quarters for the primary.

Otherwise the second size is 27 or 28 and no third size exceeds
19. Use the [column at $103/2$](intersections61.md) in eighths.
The following bounds include all marks.

| Condition | Primary | Secondary | Total |
|---|---:|---:|---:|
| General | 2460 | 594 | 3054 |
| Exclude a 27-circle of sum zero | 2484 | 560 | 3044 |
| A 41-path with reflected sum 55 | 2552 | 496 | 3048 |

For single pieces apply the [secondary models](tails61.md#secondary-prices)
at 27 and 28. Every noncircle fits 560. A 27-circle of sum
zero has 109 triples and fits 594. The other normalized 27-circle
and a 28-circle have at most three marks and fit 560. Include
several pieces on a circle using its full domain size and
the same mark ceiling. Other classes have at most 63 sites
individually, including the mixed pair. Two distinct classes
have at most 66 combined. Three or more leave at most
$117-57=60$. The partition test through 66 gives at most 560.

For the second row it suffices that the primary has 49 triples
left after any nine deletions and 52 left after eight.
Indeed a 27-circle with at most eight primary points would
have at most $591-52-\lceil(27\cdot34-57)/2\rceil=108$ triples.
With nine common points use the [ordinary-pair comparison](intersections61.md#a-count-on-any-secondary-selection)
with 42 selected points. Now $x-y-z=23-k$ and the ordinary
pair allowance on the primary is $441-2T-2G$ since
$\binom{42}2-420=441$. Thus $2R+2w\le441-k(23-k)$.
But $2(49+109)>315$.

In the last row, at most three exterior triples remain for any
secondary model after deleting at most nine common points with
the 41-path. This excludes all [large circles](ovalchords61.md#secondary-circles)
and every tested model with price above 496. There are at least
61 intact primary triples after any nine deletions from that path,
so the secondary has at most 99 internal triples. With two
classes at least 38 are lost to expansion. With one noncircle
class the 63-site bound suffices. The partition price through 63
is at most 496.

## Primary intervals and partitions

Apply the [same interval tests](finish41.md#primary-intervals)
with the additional models at length 42. For three distinct
paths the size is at most 108 and there are no marks. Every
domain has at most 141 sites. Every single piece fits the
general primary price unless the appropriate stronger condition
on secondaries was verified by deleting common points or by
the spare test. For a large repeated-path piece use all
mandatory AAB triples including endpoints in the deletion test.

Use the grid widths, raised to 18 at 21, and the following
additional minima for the partitions.

| Sites at least | 100 | 103 | 109 | 114 | 118 | 122 |
|---:|---:|---:|---:|---:|---:|---:|
| Chains at least | 35 | 36 | 37 | 38 | 39 | 40 |

The [dense calculation](fan-labels-dense.md) at nominal limit
220 gives 138 sites for two distinct contributing classes,
using the same closed-coset and path separation tests as at 41.
Every exceptional pair has one class below 21 sites. Three
or more classes have at most $220-57=163$ sites. Partitioning
158 through 163 sites into classes and adding their individual
expansions always exceeds 220, also for two classes.

* Three or more pieces through 157 sites fit 2460.
* Two pieces through 136 sites fit 2460. Above 136 in one
  class only paths remain. Their [pivot windows](pivots62.md)
  admit at most four marks across the class, two for each
  sign. The price then fits 2478 and the two deletion bounds
  in the second row hold.
* For two pieces in different classes with total 137 or 138,
  only sizes 24 and 113 can exceed 2460. They fit 2484.
  This exception requires at most 37 chains on the large piece.
  The projection enumeration checks both deletion bounds on
  every domain that allows 113 sites within that width.

At 51 convert single prices on the grid and rescan the
partitions directly. The [integer check](finish42.py) gives
gaps $15393/86216$ and $53637/1024744$ respectively. The
[replay](audit_finish42.py) rebuilds spare fees by pair completion,
uses alternative pivot windows, branches on deleted ranks, and
prices partitions in forward order. The geometric assumptions
are unchanged.
