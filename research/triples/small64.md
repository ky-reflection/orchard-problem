# Small secondary curves when the primary contains 44 of 64 points

Assume the [frontier hypotheses](frontier60.md) and the situation
of [the last case at 64](last64.md). No four originals are collinear.
Suppose every other integral cubic contains at most 26 smooth
originals. The total secondary charge at $P=48,\lambda=5/2$ is
at most **63**.

## Individual bounds

Write $a$ for the size of a secondary. Call it full if its entire
smooth original set is a closed circle in step coordinates. Use
the [21-site cutoff](chords66.md#a-price-of-five-halves-per-mark)
and $D=6v-12j+66$ before marks. The bounds include all marks.

| $a$ | Other supports | Full circle |
|---:|---:|---:|
| 21 | 0 | 1.5 |
| 22 | 5 | 7.5 |
| 23 | 11 | 16 |
| 24 | 19.5 | 25.5 |
| 25 | 29 | 34 |
| 26 | 40 | 43.5 |

At 25 and 26 the first column follows from the
[proper-support calculation](outer64.md#the-secondary-price).
For full circles at 24, 25 and 26 the [unmarked bounds](side_boxes.py)
are 18, 24 and 36. With collinear sum $t$, count all pairs of
a pivot rank $z$ and a tangent rank $e$ with
$$
 z+2e=t\bmod a,\quad 3z-t\in[-3,3]\bmod a,\quad
 z-e\notin\{0,1,-1\}\bmod a .
$$
These are necessary by the [consecutive lists and flex](polyfan_flex.md).
Each pair permits at most one claim at the ordinary tangent.
The respective counts are 3, 4 and 3. Translation and sign allow
$t=0$ for $3\nmid a$ and $t=0,1$ otherwise.

For the other entries at 21 through 24, the single domains
have fewer than 42 sites and the [dense pair test](fan-labels-dense.md)
gives a two-class cutoff of 41. Thus one positive signed piece
suffices. Use the [small domains](polyfan_flex_boxes.py), in
which concatenating several paths gives a rank domain. Take
each intersection with three coordinate intervals, of size $v$
and width sum $j$. If $D+15$ exceeds the proposed bound, one more
chain or two omitted sites already suffice. For zero or one
omission retain only subsets of size $u\ge21$ whose induced
degree sum is $6u-2j$. Indeed with all widths attained, the
induced graph has at most this degree sum, and the retained
piece must attain it. Count the degree-five sites and charge
at most six of them.

For a complete mixed pair with circles of size $N=11,12$, the
separate circle contributes zero. The mixed size is bounded by
$V=N(N-5)/2$. To have $D\ge-12$ requires $j\le (V+13)/2<4N$.
Use the [lifted pair](fan-labels.md) with coordinates
$(q,q+d,-2q-d)$ and $3\le d\le N-3$. Translate the least $q$
to zero. The other two widths sum to at least the first width
plus one. Truncate the box count at $V$. The price is below
$-12$ or equals $-12$ with $j\le17$, so the signed charge is zero
by the same small-piece test.

## Nine common originals

Two distinct full circles in the table can share at most eight
originals, except possibly two of order 22. In that exception,
if they share nine, all nine have even ranks on each circle
after normalization to sum zero.

Indeed Bézout makes nine common originals a complete intersection.
Their rank sum on either cubic must be $3t$ modulo its order by
the [divisor argument](nine.md#the-sum-at-a-complete-intersection).
Write $T$ for the number of common triples, and $B$ for the
number of distinct tangent pairs within the nine on one circle.
Here tangency refers to the cubic, irrespective of other
originals on the line. Each pair outside the common triples
must be a tangent pair on at least one curve. Otherwise the two
further intersections are distinct originals, giving a four-point
line. Hence the two scores $3T+2B$ sum to at least 72.

Prescribe eight ranks in increasing order. The residue of the
ninth is determined. Keep it only if larger than the eighth.
The exact maxima over these choices are as follows.

| Order | 21 | 21 | 22 | 23 | 24 | 24 | 25 | 26 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $t$ | 0 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| Maximum | 32 | 33 | 36 | 32 | 33 | 35 | 32 | 32 |

All five occurrences of 36 have eight triples and six tangent
pairs, and use only even ranks. This proves the assertion.

## Packing

List the charged secondaries in decreasing size, with full ones
first in ties. For a prefix of length $r$ and total size $H$ let
$b$ count its full circles, $c$ its full circles of size 22.
Use the [balanced incidence bound](middle60.md)
$$
 L(44,9r)+L(20,H-9r)
 \le 9\binom r2-\binom b2+\binom c2,\qquad
 L(s,v)=\sum_{i=0}^{v-1}\lfloor i/s\rfloor .
$$
Moving an incidence to the 44 points until they carry $9r$
can only lower the balanced minimum because each row has at
least 21 entries. The right side uses the preceding intersection
bound. Enumerating the prefixes leaves four with charge above 63.

| Sizes | Number of full 22s | Charge | Slack in the packing bound |
|---|---:|---:|---:|
| Nine 22s | 9 | 67.5 | 2 |
| Nine 22s | 8 | 65 | 2 |
| One nonfull 25 and five 22s | 5 | 66.5 | 1 |
| One nonfull 25 and five 22s | 4 | 64 | 1 |

In either nine-row case at most two pairs of full 22s miss the
nine-point maximum. Discard one endpoint per such pair. At least
six full 22s remain with pairwise disjoint sets of eleven odd
ranks. They require at least 66 originals.

In either six-row case, the 25 and any 22 use at least 16 and 13
of the 20 exterior originals. They already share at least nine
there. Equality is necessary. Both sizes must meet the primary in
exactly nine, and every 22 contains all four exterior originals
missed by the 25. With 81 exterior incidences at least four
columns must therefore have load at least five. The total number
of pairwise intersections is at least
$$
 L(44,54) + 4\binom52 + L(16,61) = 10+40+87 =137>135 .
$$
This proves the bound. [small64.py](small64.py) checks the
inequalities. [audit_small64.py](audit_small64.py) uses interval
masks, joins four ranks to five, and minimizes over every possible
inside incidence count.
