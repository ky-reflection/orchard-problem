# The first four residual populations at 60

Assume the [frontier hypotheses](frontier60.md). By the
[high-line comparison](euler65.md) a counterexample at 60 has
exactly 572 triple lines, 54 ordinary lines and no line of higher
multiplicity. We exclude largest smooth populations $38\le m\le41$.
Write $a$ for the next largest, zero if absent.

## Three prices

Keep $P=48$ and write $D=6v-12j+66$ for the unmarked piece
bound. Use the [separate ear payments](rays65.md) at the first
two rates and the [new column](four60.csv) at the third.

| Price per retained mark | Demand | Least support for a positive charge |
|---:|---:|---:|
| $3/2$ | $763278/1951$ | 22 |
| $5/2$ | $1466553/3560$ | 21 |
| $4$ | $1298031/2962$ | 21 |

At price four the column has $X=-29645/5924$, $E=16$ and zero
support coefficient. Replay all 27,179 inequalities with the
ear payments unchanged in form. For a triangulated hexagon only
one vertex can have degree five, since it uses all three diagonals.
The [polygon count](rays65.md#small-pieces) gives at most two
such vertices at seven and at most three at eight. For $v\ge9$
the polygon deficit $6v-30$ pays all six marks. With no interior
vertex and nonpositive Euler characteristic the deficit is at
least $6v$. The seven-site wheel has no mark.

For an interior piece with $8\le v\le20$ a positive charge would
require $j\le17$, so even a mixed pair lifts. Enumerate the actual
projection widths in nondecreasing order with sum $10\le J\le17$.
A singleton width would force $j\ge2v+1$, already sufficient.
Translate the minima to zero and take every constant-sum plane and
every subset meeting all levels while $D(v,J)+24>0$. Compute the
induced edge count $e$ and the number $d_5$ of sites of degree five.
In every case
$$
 D(v,3v-e)+4\min(6,d_5)\le0 .
$$
Deleting a unit edge costs twelve and can add at most two marks.
For supports through 20 the same test on boxes in the actual
[label domains](fan-labels.md) handles $v\ge21$. For two complete
circles of size $N\le10$ put $V=N(N-5)/2$. A contributing mixed
piece would have $N\ge8$ and $j\le\lfloor(V+14)/2\rfloor<4N$.
In the lifted strip of [the two-circle test](centres62.md), even
truncating the interval count at $V$ and adding all 24 units gives
a nonpositive amount.

## Primary prices and the highest marks

Use the [exclusive budgets](polyfan_rim.md#a-cut-on-the-exclusive-points)
with the following ordinary piece limits and two-class cutoffs.
Include actual prices, triple counts and exclusive degrees for all
exceptional full length sums and splits, and the circle and complete
pair bounds. As in [the two-rate check](joint64.md), test the
two-class limits also with all exceptional sums included.

| Size | Ordinary limit | Two-class cutoff | Whole unmarked ceiling |
|---:|---:|---:|---:|
| 27 | 42 | 55 | 54 |
| 28 | 48 | 60 | 66 |
| 29 | 60 | 66 | 84 |
| 30 | 84 | 73 | 108 |
| 31 | 102 | 80 | 126 |
| 38 | 240 | 137 | 264 |
| 39 | 270 | 146 | 294 |
| 40 | 306 | 156 | 324 |
| 41 | 324 | 165 | 360 |

At 40 a piece cap of 318 gives that same whole cap. At 41 this
holds for each cap from 336 to 360 by six. Hence above 318 at
40 or 336 at 41 the actual large piece is decisive. For marks
we need only the following largest cases. The split column gives
the oval size $N$ with path length $x=m-N$.

| $m$ | $D$ | Literal rank sums | $N$ | Marks at most |
|---:|---:|---|---|---:|
| 40 | 324 | 57–60 | 23, 24 | 4 |
| 41 | 354 | 58, 59, 61, 62 | 23, 25 | 4 |
| 41 | 360 | 60 | 24 | 2 |

These models use every point, so another step has at most the
two endpoints and cannot carry a mark. In a split the pivot is
on the path and must have two occupied neighbours on either side.
The flex therefore lies in $[1,x-2]$ of length less than $2N/3$.
In a rank model use [the central flex test](joint64.md). For
$|3z-t|\le3$, $2\le z\le m-3$, $3\le e\le m-4$ and $|z-e|\ge3$,
one has $0<|z+2e-t|<m$. The absolute difference cannot be a
full turn of the step since a full path has circumference $>m-1$.
Thus at most two flexes, each with at most two marks, remain.

For the final row on the split, a pseudoline flex at an occupied
rank would close the pseudoline grid under triple completion.
Together with the mixed relation it puts both components in a
closed grid of size 48, excluded by [restoration](path-bounds.md).
Only even or only odd pivots are possible by the mixed sum modulo
24. Two distinct marks at a flex would force two pivots at distance
two with the intermediate rank a flex. Thus each flex pays once.

On the path with $t=60$ let $H>40$ be the circumference in step
units. Only the flexes at offsets $\pm H/3$ from 20 are possible.
For a mark at $z$, $|\,|3z-60|-H|\le3$. A nonzero $z+2e-60$ would
have absolute value $H$ since it is at most 52. For all the allowed
$z,e$, an absolute value of at least 41 fails the flex inequality.
Thus every pivot is even. A pair at one flex again forces its
midpoint $b$ to be a flex. Now $H=|3b-60|$ is an integer, and
each such order above 40 gives more than 209 internal triples by
counting rank sums modulo $H$. This exceeds the nominal ceiling.
The noncompact case has only the excluded central flex.

## Small secondaries

The [balanced prefix recursion](faces67.md#final-comparisons) gives
the first two rows below. For the next two use the light and full
prices and the nine-point restrictions of [the small-circle
calculation](small64.md). Its two-class cutoffs are checked anew
at 60. For a prefix of $q$ rows of size sum $h$, containing $b$
full circles of which $c$ have order 22, require
$$
 L(m,9q)+L(60-m,h-9q)+\binom b2-\binom c2\le9\binom q2,
 \quad L(s,w)=\sum_{i=0}^{w-1}\lfloor i/s\rfloor .
$$

| $m$ | Maximum $a$ | Rate | Marked primary | Remaining charge | Total |
|---:|---:|---:|---:|---:|---:|
| 38 | 29 | 1.5 | 273 | 94.5 | 367.5 |
| 39 | 28 | 1.5 | 303 | 75 | 378 |
| 40 | 26 | 2.5 | 339 | 60 | 399 |
| 41 | 26 | 2.5 | 365 | 45.5 | 410.5 |

## Two large supports

For larger $a$ use the joint unmarked ceiling, listed in increasing
order of $a$. Every third row has at most $87-m-a$ points by
Bézout and inclusion-exclusion.

| $m$ | $a$ | Unmarked sum | Marked upper bounds |
|---:|---|---|---|
| 38 | 30–31 | 348, 366 | 366, 384 |
| 39 | 29–30 | 366, 378 | 384, 408 |
| 40 | 27–29 | 378, 378, 396 | 408, 408, 438 |
| 41 | 27–28 | 408, 414 | 438, 438 |

Use rate 1.5 through 366, rate 2.5 at 378 and rate four above it.
At $(40,29)$ a sum above 390 needs the 324 primary, with at most
four marks. Thus the bound is $\max(390+48,396+40)=438$.

At 41, first suppose the secondary contains a closed circle of
order 27 or 28. The unmarked primary is at most 336. Indeed all
larger possibilities use a full path of sum 56 through 64 or a
full split of oval size 22 through 26. The [nine deletions](deletion64.md)
leave at least 60 intact triples on the primary in every case.
For circle size $h$, however, the number off the circle is at most
$$
 572-\lfloor h(h-3)/6\rfloor-\lceil(h(60-h)-54)/2\rceil<60 .
$$
The circle and its possible spare cost at most $54+24$ at order
27, by the class test with circle limit 27. The full 28-circle
costs at most $66+12$ by the three pivot-tangent pairs of
[the circle test](centres62.md). Thus $336+24+78=438$ suffices.

Otherwise the secondary costs at most 66. In fact, a single
ordinary class has at most 60 sites, and so do two classes
together. Three classes require $3(21+16+3)>117$ nominal triples.
For two positive pieces use the [domain capacities](fan-labels.md)
with circle limit 26, summing their unmarked prices to at most 36.
The complete mixed pair costs at most $24+24$. A single piece
through 42 sites has $D\le42$ by the width inequality. Starting
at 43 use the induced graph test above on every interval box,
now with target 66. All cases above 66 use all interior path
ranks, either on a rank model or on a split. Apply the
[mark pivot test](pivots62.md) on the degree-five sites. The
order test uses the pure ceiling here, the same at 60 and 62.
This gives 66 in every case. On the primary take
$\max(348+24,354+16,360+8)=372$, giving $372+66=438$.

The smallest margin at price four is $675/2962$.
[Local and interval checks](four60.py), [direct comparisons](opening60.py)
and [the alternate replay](audit_opening60.py) are included in
the frontier calculation. The alternate check uses oriented local
walks, circumference windows, a deletion recurrence, forward class
prices and the full list of undominated and dominated offers.
