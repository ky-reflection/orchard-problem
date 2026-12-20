# Central sums on a 41-point path at 61

Use the [frontier hypotheses](frontier60.md). Suppose the primary has
41 smooth originals, all on an actual path. A violation has 591
triples, 57 ordinary lines and no high line. We exclude rank sums
55 through 65, with **no** extra requirement on exterior triples.

Reflect ranks about 20 to reduce to $55\le t\le60$. Let $T$ count
the internal triples and $B$ the exact triples with two selected
points. The [exterior count](chords61.md#triple-counts) gives
$B\ge401-T$ and the nominal limit is $T\le209$. Orders $41\le
q\le120-t$ require separate checks, with $q\le52$ already over
budget. All larger orders, including infinite order, have a single
literal sum.

## Finite arcs

For $53\le q\le58$, and also the remaining small orders at
$t=55,56$, use the [three-arc argument](chains64.md#small-orders).
Indeed the real period exceeds 40 steps and divides $q\le65$.
Include tangents. Charge each pair of selected ranks its
[listed fee](shortarc61.csv) in ten-thousandths, zero if absent.
This can be paid once overall since only one exterior original can
use the pair. At each exterior point give the corresponding mark
weight 10000 less its fee.

For each constant lifted sum list the triples $a\le b\le c<a+q$
with exactly two distinct selected residues. At each triple keep
the greatest total weight for each initial left endpoint and
numbers of middle drops of two and three. The transition increases
both outer slots strictly and decreases the middle strictly.
Require an occupied span shorter than $q$. Keep maxima for each
span and both drop counts. Choose up to three disjoint spans
cyclically, allowing at most three drops of two and six drops of
three in total. If the maximum is $M$ and the sum of fees is $F$,
then
$$
 10000 B\le F+20M <10000(401-T).
$$
The minimum slack over 49 cases is 95000. The
[reverse calculation](audit_shortarc61.py) reflects the ranks,
completes pairs, extends chains from their final triples and tests
all cuts of the circle.

## Literal lists

For the remaining cases use the [endpoint and sum
payments](chords61.md#charging-endpoints-and-pair-sums) with
$S=40$, $d=80-t$. Order zero in [the table](longlist61.csv)
represents all large orders and requires every width $0\le g\le d$.
At finite orders through $120-t$ use the truncated lists and $g=d$.
Count every selected tangent separately once. With $\tau$ such
tangents the comparison in hundred-thousandths is
$$
 F+20M <100000(401-T-\tau).
$$
The [integer check](shortarc61.py) generates the full set of jobs
before reading either certificate. It recomputes the literal costs
in both directions with minimum slack 5863 over 155 cases.
