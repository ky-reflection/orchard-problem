# Six units per retained mark at 62

Under the [frontier assumptions](frontier60.md) the largest smooth
population at 62 cannot be 41. A violation would have 611 triples,
58 ordinary lines and no high line. The nominal budget of the
primary is 209. Write $a$ for the next largest population, at most
30. The following rates all use the [ordinary turn](turn61.md).

| $P$ | Mark price | Demand at 62 | Use |
|---:|---:|---:|---|
| $272/5$ | 4 | $4987426/14765$ | $a\le25$, light 26 |
| $253/5$ | 4 | $15232528/34875$ | full 26, 27–28, expensive 29–30 |
| 52 | 6 | $3190649/7341$ | remaining 29–30 |

## Small pieces

The first two [columns](slope61.csv) were used at 61. For the
third see [the six-unit columns](six62.csv). The price change
affects only retained marks. Keep the [ear rules](rays65.md),
including the separate checks at three through five vertices.
For a polygon on $v\ge6$ vertices the unmarked deficit is
$(13-6)(v-6)+6$. Its number of degree-five vertices is at most
$\lfloor(2v-6)/3\rfloor$ by counting the ends of diagonals, and
at six at most one as every diagonal would meet it. This suffices
even at six units per mark. With no interior and nonpositive Euler
characteristic the deficit is at least $7v$. The wheel on seven
vertices has no mark.

Use the grid and projection calculation of [the first price at
four](opening60.md). An interior piece has signed upper bound
$$6v-13(j-9)-42+6s$$
with at most six marks $s$ on degree-five sites. For sizes 8
through 20 test every projection width sum from 10 through 17,
with all constant-sum sections and all subsets meeting the
levels, up to translation, permutation and simultaneous reversal.
The singleton-width case has $j\ge2v+1$. For a mixed complete
pair with a contributing piece of at least eight sites, its order
is at least 8 and these widths lift. Removing a unit edge costs
13 and creates at most two marks. All prices are nonpositive.
The same check at 21 shows any positive contribution there has
$j\ge18$. In fact at 21 sites on a smaller width sum the induced
graph itself has nonpositive price. Test the actual domains on
supports of size at most 20 as well. At sizes through 22 there is
room for at most one positive piece by the class sizes and
expansion. For the mixed strip at orders 10 and 11 use $j\le20$
and $j\le23$ respectively. Truncate each interval box at
$N(N-5)/2$. Even with six marks the strip price is nonpositive.

At the second rate use this same small-support enumeration at
21 and 22. At 21 the price is at most $3/20$, at 22 without a
full 22-circle at most $43/20$. At most 29 supports of size 21
can contribute since each uses at least 21 distinct retained
vertices out of 611.

## Smaller secondaries

At the first rate the primary costs at most $1572/5$. Use
[interval boxes, omitted sites and pivot windows](slope61.md),
with at most 145 sites in a single class, two-class cutoff 165,
and a grid price sum for several pieces. For three classes use
$209-3\cdot19\le165$, and for two pieces above 145 sites impose
the two expansion costs separately. Complete pairs are impossible
at odd size, and a circle of at most 32 points fits by its
unmarked price 150 at 48.

For $a\le25$ the [balanced prefix test](narrow62.md) with blocks
41 and 21 gives at most 102 fifths. A light 26 costs at most
110 fifths and leaves at most 22 on any third curve. Thus
$(1572+110)/5$ suffices.

For a full 26-circle use the second rate and the unmarked ceilings
at 48 of 360 on the primary and [36 on the circle](last60.md).
Convert by the [width loss](slope61.md), checked through 360.
The other rows have size at most 22. A full 22 would share at
most eight with the 26 by the [nine-point argument](small64.md),
contradicting $41+26+22-9-9-8>62$. Six rows of 22 along with
the 26 would have inside and outside loads costing at least
$F(41,63)+F(21,96)=196>9\binom72$. Hence the bill is at most
$364.5+52.2+5(2.15)+29(0.15)=431.8$.

## Two large rows

Use the same joint and exclusive bounds as at [38](slope61.md).
At 41 the ordinary piece limit is 300. Test exceptional path
sums and splits at lengths 40 and 41. At 27 use the limit 42
and two-class cutoff 55. At 28–30 retain the previous limits.
For $a=29,30$ denote the nominal count on the secondary by $w$.
When $w\ge117$ the secondary degree on exclusive points is at
least $3w-9\cdot14$. The bounds at the second rate are

| $a$ | Extra condition | Total |
|---:|---|---:|
| 27 | Include $29(0.15)$ for rows of size 21 | 431.75 |
| 28 | | 433.4 |
| 29 | $w\ge117$ | 420.75 |
| 30 | $w\ge117$ | 432.1 |

A third curve has at most $48-a$ points. For $w\le116$ at 29
or 30, use the third rate. The primary costs at most 346 and the
secondary at most 87. The same single-piece and multiple-piece
tests apply. For the primary keep the previous class sizes.
For the secondary no circle exceeds 27, since 28 would already
use at least 117 triples. Use unmarked price at most 54 at 48
on these circles. For a complete pair on 30 use 38 before marks
at 52. The other cases have single class ceilings 64 and 66,
and two-class cutoffs 66 and 76 at 29 and 30. The nominal limit
116 leaves at most 59 sites for three or more classes. Thus
$346+87=433$ suffices, with gap $11996/7341$ in this comparison.

The [direct calculation](six62.py) uses integer numerators.
The [alternate check](audit_six62.py) verifies local prices in
both orientations, tests pivot windows on peeled boxes, and
replays the joint comparisons with all nominal counts before
pruning. The geometric arguments remain inputs to the checks.
