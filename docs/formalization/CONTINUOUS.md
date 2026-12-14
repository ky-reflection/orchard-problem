# A continuous maximum theorem for real point sets

[Real definition and construction](REAL.md) · [Dual arrangement](ARRANGEMENT.md) · [Cubic estimates](SMOOTH.md) · [Verification](AUDIT.md)

The [directional count](DIRECTIONS.md) improves the range to $n\ge6938$.
[Ordinary crossings](CROSSINGS.md) improve it further to $n\ge2240$.
This page derives the original bound and the common geometric steps.

Write $T(S)$ for the number of distinct affine lines containing exactly
three points of the real set $S$, and $F(n)=\lfloor n(n-3)/6\rfloor+1$.
The [first complete chain](../../Orchard/SweepUpper.lean) proves
$$
\max_{S\subset\mathbb R^2,\ |S|=n} T(S)=F(n)
\quad\text{for every integer } n\ge95\,496\,492.
$$

```lean
theorem Orchard.upper_from_95496492 (n : ℕ) (hn : 95496492 ≤ n) :
    Orchard.Upper n

theorem Orchard.maximum_from_95496492 (n : ℕ) (hn : 95496492 ≤ n) :
    Orchard.Maximum n
```

`Upper n` quantifies over all finite real point sets of that size.
`Maximum n` is an `IsGreatest` statement. The proof below explains the
large constant so that each loss can be revisited independently.
The separate [numerical threshold 75](../../research/triples/orchard_75.lean)
uses substantially sharper geometric inputs.

## 1. Count failures on both sheets

Assume $T(S)>F(n)$. Let $D$ be the number of unordered pairs on lines
of size other than three. The [pair equation](../../Orchard/Budget.lean)
gives $D\le n-4-2[3\mid n]$. There is an exact triple and $n\ge4$,
so $S$ is noncollinear.

A chamber is good if it has exactly three sides and every pair of sides
meets at an exact triple. Charge every other chamber its side count.
By [Melchior's identity](ARRANGEMENT.md) the nontriangular chambers
cost at most $8t_2$, where $t_2$ is the number of ordinary primal lines.
For a fixed ordered pair of distinct sides, at most
[eight triangles](../../Orchard/DualCorners.lean) can have both.
There are two antipodal directions and two choices for each side sign.
The direction fixes all signs away from the common vertex. On the
first open wall the sign of the second side fixes every other test
through the vertex. This last step also works at high multiplicity.

Each remaining bad triangle supplies both orders of a defective pair.
The $2D$ ordered pairs thus account for at most $8D$ bad triangles.
The [initial cost](../../Orchard/DualErrors.lean) is at most $32D$.
Consider chambers at distances one, two and three from these failures,
where one step crosses a side. The [successive layers](../../Orchard/DualLayers.lean)
have sizes at most $32D$, $64D$, $128D$. Indeed each newly reached
triangle has at least one side leading back, leaving at most two
for the next layer. Including their three sides, the total charge
for all chambers failing the radius-three test is at most
$$
32D+3(32+64+128)D=704D.
$$

## 2. Read the rows on each support

For each original $p$, [choose a coefficient line](../../Orchard/SweepOrder.lean)
in its wall, parametrized by $w+tv$. No other original vanishes on $v$.
Equal parameter roots are exactly equal primal directions through $p$.
Sort the distinct roots. The [open intervals](../../Orchard/DualSweep.lean)
between consecutive roots give distinct chambers on the positive
side of $p$, with weak sign witnesses at both endpoints. Moving past
a root changes precisely the signs of the other points on that primal
line. The open chain omits the gap through the cut. The cost includes
one extra piece per pivot.

At a triangular chamber, each pair of its sides gives a weak vertex
witness in one of the two antipodal directions. If the intersection
is regular, [crossing one side](../../Orchard/DualFlip.lean) replaces
the incident second side by the third member of that triple. Indeed
the second side cannot persist on both sides of the crossing. Combining
its two strict wall witnesses would make two tests zero while the third
remains strict. Some other defining inequality must vanish there by
the [facet argument](../../Orchard/DualFacets.lean).

This determines the [partner names](../../Orchard/SweepNames.lean)
$q_i,r_i$ consistently. The central triple is $p,q_i,r_i$.
The positive triangle on gap $i$ has sides $p,r_i,q_{i+1}$.
The next positive triangle is obtained by crossing $q_{i+1}$ and
$r_{i+1}$. The [intermediate triangle](../../Orchard/DualRow.lean)
has these two sides and one more side $u$. Reading it from both
directions proves that the apex triples $u,q_{i+1},r_i$ use the
same $u$ throughout. Across $p$ one gets the other fixed row
$v,r_{i+1},q_i$. Crossing $u$ in the intermediate triangles gives
a new chain with one fewer column. Its fixed row supplies all the
required outer triples $w,q_{i+2},r_i$. This uses at most three
crossings from the original chain.

[The resulting runs](../../Orchard/SweepRun.lean) of length at least
five satisfy the incidence hypotheses on every window. From
[nine-point interpolation](../../Orchard/StripInterpolation.lean),
[hexagon completion](../../Orchard/StripHexagon.lean) and
[row propagation](../../Orchard/StripPropagation.lean) one obtains
a single cubic through the pivot and every partner. The
[four-row lemma](../../Orchard/StripSeeds.lean) supplies the shifted
pairs avoiding a prescribed column. Thus [the same list of runs](../../Orchard/ArrangementRuns.lean)
gives the supported paths and the factor tests.

## 3. Pay once for each run

Cut at every failed gap. If there are $b_p$ such gaps there are
at most $b_p+1$ pieces. Retain a piece of at least five columns at
price eight. A shorter piece has at most eight regular partners.
Add the defect degree of $p$ for all nontriple partners. The
[partition proof](../../Orchard/RunPartition.lean) charges the actual
complement of the union, so overlapping partner sets pose no problem.
Let $J$ be the sum over pivots of eight times the number of retained
paths plus the number of uncovered partners. Then
$$
J\le8\sum_p b_p+8n+2D\le(8\cdot704+10)n=5642n.
$$

## 4. Force a large cubic

The [coarse tail](../../Orchard/CoarseTail.lean) applies whenever
$C\ge10$, $J\le Cn$ and $n\ge3C^2$. More than a third of the pivots
are on no high line, by the cost of high pairs. One of those pivots
has charge at most $3C$. The covering inequality forces a path of
size $s$ with $5n\le2Cs$. This exceeds twice the maximum line size
$L$, since $L(L-1)\le2(n-4)$. The [support classification](../../Orchard/StripFactors.lean)
excludes the line alternatives. The exterior-conic alternative would
put the chosen pivot on a high line.

The remaining cubic has no line component and contains $a$ originals
with $5n\le2Ca$. At each exterior pivot every supporting cubic meets
it in at most nine points. Summing the actual charges gives
$8a(n-a)\le9Cn$, hence $20(n-a)\le9C^2$. At most one original on
the cubic is singular. The [near-cubic bound](../../Orchard/CubicUpper.lean)
now applies to the smooth originals and all remaining points, a
contradiction. Substituting $C=5642$ gives $3C^2=95\,496\,492$.
The matching [cyclic construction](../../Orchard/Lower.lean) gives
the maximum.

## The optimal threshold

[`leastThreshold`](../../Orchard/Threshold.lean) is the least $N$
such that every size from $N$ has the asserted maximum. The existence
proof above and [the real obstruction at 19](../../Orchard/NineteenResult.lean)
give $20\le N\le95\,496\,492$. The theorem `last_witness` certifies
the existence of a real violating set at $N-1$ by minimality and the
lower construction. It neither evaluates $N$ nor identifies a new
exception. `threshold_eq_iff` gives an acceptance test for any proposed
positive exact value.
