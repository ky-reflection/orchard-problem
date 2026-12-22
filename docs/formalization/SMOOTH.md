# Real rows and the smooth-subset argument

[Main ledger](OBLIGATIONS.md) · [Geometric inputs](GEOMETRY.md) · [Real defect counts](DEFECTS.md)

## Real upper bounds proved here

Let $F$ be a real polynomial of degree three whose zero set contains no
affine line. Let $S$ be any finite set of distinct real points. Write
$m$ for the number of originals on the smooth locus and $k$ for all
others, including a possible singular point. The [real upper bounds](../../Orchard/CubicUpper.lean)
are as follows.

* `smooth_upper` bounds the exact triple count **on the smooth subset**
  by the formula at $m$ whenever $m\ge17$. In particular
  `on_cubic_upper` bounds all of $S$ when $k=0$.
* `near_cubic_upper` bounds the count **on all of $S$** by the formula
  at $m+k$ when $m\ge161$ and $64(k+4)\le15(m-4)$.

* [The two restored regions](../../Orchard/RestoreUpper.lean) give the
  upper bound on $S$ if $m\ge70$ and $m\ge4k+14$, or if
  $70m\ge239k+10200$. Both statements allow $k=0$.

The hypotheses describe incidence with the chosen cubic. They require
neither a maximal cubic nor an assumed group, projection or arithmetic
certificate. They do not cover an arbitrary set for which no such cubic
has been found. The first two bounds yield `Violates.cubic_tests`, which
supplies the smooth exclusions of the retained-strip theorem.

## Finite incidence family

Fix the original finite real set $S$ and a row threshold $d\ge10$.
A row is the **entire** smooth zero set in $S$ of a full cubic with
no real line component, provided this set has at least $d$ members.
[The labels](../../Orchard/RealRows.lean) form a filtered powerset of
$S$. There is no assumption that the space of coefficients is finite.
The affine nine-intersection bound proves that equal labels require
proportional equations. Conversely, proportionality gives the same
vanishing and smoothness. Thus an arbitrary representative per label
correctly marks every point in every column. A singular original is not
marked. [The decomposition](../../Orchard/SmoothRows.lean) counts it
among the exceptions, with at most one singular original.

`RealRows.rows` supplies `OrchardPlane.Rows`. Its ordered matrix and
certificate theorems now apply directly. [`RealRows.family`](../../Orchard/RowFamily.lean)
uses the actual columns of $S$ and the requested reference bound $N$.
It also covers the empty family. The maximum row size is attained for
a nonempty family. Removal, the choice of a largest row and passage
from signed to positive contributions use the same set of rows.
At $282\le n\le1399$, `late_exclusion` requires the stated cap and
`Contributions` for each eligible band with reference size
$\max(n,283)$. Producing these inequalities is still a geometric
obligation.

## D3-GROUP

A [projective cubic](../../Orchard/ProjectiveCubic.lean) has a full
affine equation and no real line component. Use normalized representatives
of the smooth real projective points, including infinity. For two distinct
points the remaining root of the restriction to their line is given by
the two mixed coefficients of the cubic. For a repeated point use the
tangent direction, retaining multiplicity three at a flex.
[The chord and tangent operation](../../Orchard/CubicStar.lean) $x*y$
is symmetric and satisfies $x*(x*y)=y$. Its output is a valid smooth
point even on a singular cubic.

[`StarGroup`](../../Orchard/StarGroup.lean) isolates the medial law
$$
(a*b)*(c*d)=(a*c)*(b*d).
$$
Given this law and any smooth origin $o$, define $x+y=o*(x*y)$.
The medial law for $+$ with the third input $o$ gives associativity.
The inverse is $x*(o*o)$ and the fixed collinear sum is $\kappa=o*o$.
Then $\kappa-(x+y)=x*y$. The affine labels are injective on the smooth
subset.

The medial identity is now [proved for every four smooth real projective
points](../../Orchard/CubicMedial.lean). The following are the main steps.

1. For eight distinct affine points, use three lines in each direction
   of a [grid](../../Orchard/CubicGrid.lean). Their two cubic products
   and the original cubic enter the eight-point pencil. Restricting on
   the final lines identifies the remaining intersections.
2. The [line at infinity](../../Orchard/CubicFinite.lean) contains at most
   three smooth points. A real monic cubic on each fibre after a shear
   gives infinitely many real zeros. At most one is singular. These facts,
   injectivity of a chord involution and finiteness of each doubling fibre
   allow successive choices avoiding finitely many exceptions.
3. At a fixed smooth point $P$, a [tangent and transverse frame](../../Orchard/CubicRegular.lean)
   removes the vanishing factor in a secant formula when the other
   point approaches $P$. This proves [continuity with the first argument
   fixed](../../Orchard/CubicLimits.lean) using nonzero representatives.
   Normalized coordinates themselves need not vary continuously.
4. For a tangent direction $U$ and a transverse direction $T$, the two
   vectors $P+t^2U\pm tT$ have opposite cubic signs for small positive
   $t$. [The intermediate value theorem](../../Orchard/CubicDensity.lean)
   provides nearby smooth points avoiding any given finite set.
   Extending the identity in one variable at a time proves the full
   statement, including coincidences and points at infinity.

### Real multiplication bounds

A smooth projective point has a nonzero first polar, so at most six
affine points have it as the residual of their tangent. To bound a
whole finite fibre, choose a single involution $x\mapsto p*x$ that
avoids infinity on that fibre. Mediality preserves equality of the
residuals. [This gives the bound six](../../Orchard/Twice.lean).
If the kernel of doubling contained more than four points, repeatedly
adjoining a disjoint translate would give subsets of sizes two, four
and eight. [The finite torsion proof](../../Orchard/Torsion.lean)
thus gives at most four solutions to $2x=t$ for every $t$.

Given a nonempty finite collection of flexes, choose one as origin.
The fixed collinear sum is now zero. The flexes lie in the kernel of
tripling. Adjoining each generator and its two translates builds a
finite subgroup killed by three. In that subgroup two different points
always complete to a third distinct point. A common affine chart gives
an actual finite real configuration in which every determined line is
a triple. [Sylvester–Gallai](../../Orchard/Sylvester.lean) forces size at
most three. [The flex bound](../../Orchard/Flex.lean) applies to all real
roots of $3x=\kappa$ without a hypothesis on real connected components.

## D3-LOSS

Let $A$ be a finite subset of an additive abelian group. Put
$m=|A|$. A pair $x,y\in A$ completes to $z=\kappa-(x+y)$. A good
pair has $z\in A$ and three distinct entries. Write $D$ for the number
of ordered failures with $z\notin A$, $b$ for the number of $x$ with
$\kappa-2x\in A$ and $f$ for the number of $x$ with $3x=\kappa$.
[The exact count](../../Orchard/SmoothCount.lean) is
$$
6T+D+3b=m^2+2f.
$$
[`GroupModel.count`](../../Orchard/GroupModel.lean) identifies $6T$ with
the number of good pairs on any injectively labelled set of real points
satisfying the collinear-sum equivalence. A fourth point is ruled out
by uniqueness of the completion. No global parametrization of an
unrelated part of the plane is assumed.

### All points labelled

[Translations](../../Orchard/SmoothTranslation.lean) with loss $x$
satisfy $x(m-x)\le D$. A gap between low and high losses gives a
[finite subgroup](../../Orchard/SmoothCoset.lean). The
[rectangles across its coset](../../Orchard/SmoothOutside.lean) bound
both the failures on the retained set and the number of outliers.
[`exists_smooth_coset`](../../Orchard/SmoothUpper.lean) gives a
completion-closed coset $C$ with at most one outlier and at most three
holes whenever $m\ge17$ and $D\le3m-8$.

For the upper bound the remaining hypotheses are at most four solutions
to $2x=t$ for every $t$ and at most three to $3x=\kappa$, tested on
finite subsets. The [closed count](../../Orchard/ClosedCoset.lean)
and [deletion correction](../../Orchard/CosetDeletion.lean) then
give `smooth_completionPairs_le`. The real entry `GroupModel.upper`
holds for $m\ge17$ with the same hypotheses.

### Small complement

Write $W\subseteq S$ for the labelled points, $A$ for their labels and
$k=|S\setminus W|$. For a violation, [`GroupModel.smooth_budget`](../../Orchard/GroupBudget.lean)
takes the internal defect graph computed in **all** of $S$. In a row of
the failure matrix, any entry outside the defect graph is either the
diagonal or determines a triple with an exterior point. The latter
point recovers the column uniquely. This proves the row limit $k+1$,
including the diagonal. [`SmoothBudget`](../../Orchard/SmallDefect.lean)
therefore supplies $D\le m(k+3)+2k-8$ and the
[charged rectangle bound](../../Orchard/SmallTranslation.lean).

In the [uniform region](../../research/triples/orchard_uniform.lean)
$$
m\ge161,\qquad k\ge1,\qquad 64(k+4)\le15(m-4),
$$
[`small_coset`](../../Orchard/SmallCoset.lean) selects a closed coset
$C$ with $s=|A\setminus C|\le4$, $u=|A\cap C|$ and $8r\le3u$ for
$r=|C\setminus A|$. The [hole identity](../../Orchard/SmallHoles.lean)
and [reinsertion estimate](../../Orchard/SmallUpper.lean) use this same
coset. [`GroupModel.capacity`](../../Orchard/Restore.lean) proves the
corresponding inequality for the real triple count,
$$
6T(S)\le \#\mathrm{goodPairs}(A\cap C)+6k(6+r)+3(k+s)(k+s-1).
$$
First restore the $s$ outliers. No pair of retained points can complete
to one of them. Next restore the $k$ exterior points. `ExteriorControl`
requires at most six exceptional lines per exterior point and a unique
line for each other completion label. Any such label on a retained
ordinary line must be missing. The remaining term pays for all pairs
among the restored points. These steps use the real edit inequalities
and allow high lines after reinsertion. `GroupModel.small_upper` thus
needs only the label model, the two multiplication bounds, the geometric
exterior control and the region conditions.

[Polar conics](../../Orchard/Polar.lean) give at most six tangency points
through an exterior original. A singular original lies on neither
a smooth tangent nor a chord through two smooth points.
[The chord lemma](../../Orchard/Chord.lean) handles a fixed completion
even when it lies at infinity. [The exterior projection](../../Orchard/StarProjection.lean)
uses these two results on all the actual chords. A repeated completion
label gives a tangent at the endpoint. A distinct completion cannot
be proportional to an exterior point. This discharges `ExteriorControl`.

### Quarter region

For $m\ge70$, $k\ge1$ and $m\ge4k+14$, [the subgroup proof](../../Orchard/QuarterCoset.lean)
gives at most two outliers. [The additive energy](../../Orchard/QuarterEnergy.lean)
is counted by sums and differences in the same subgroup. The
[density inequalities](../../Orchard/QuarterDensity.lean) use the
actual failures and holes. [`SmoothBudget.quarter_upper`](../../Orchard/QuarterUpper.lean)
uses the preceding capacity for $k+s\le11$. For $k+s\ge12$ it requires
`RestoredCounts`, including the ordinary-line inequality on the augmented
configuration. [The common chart](../../Orchard/RestoreChart.lean)
realizes this input for any finite closed coset. Take the union of
the original points and the entire projective coset, then choose an
affine chart avoiding all of them at infinity. [Transport](../../Orchard/RestoreTransport.lean)
preserves the triple count, common set of labels and ordered defects.

In that chart write $P$ for the restored coset, $B=S\cap P$ and $U=S\cup P$.
[The line count](../../Orchard/RestoreLines.lean) uses Melchior on $U$.
Each original triple retaining exactly two points and passing through
a hole becomes a high line in $U$. If there are $q$ such lines, then
$t_2(U)\ge3+q$. [Ordinary lines of the closed coset](../../Orchard/RestoreTangents.lean)
number at most $|P|$. Put $g$ equal to the number of ordered pairs of
points of $B$ that are defective in $S$. The
[ordered-pair identity](../../Orchard/RestorePairs.lean) gives, under a violation,
$$
2t_2(U)+g+2q+8\le2|S|+2t_2(P)+2|P\setminus S|\,|S\setminus P|.
$$
Here we spend pairs on each original triple involving an exterior
point before bounding the ordinary lines. The [witness](../../Orchard/RestoreReal.lean)
supplies both restoration certificates for the actual group model.

## G-TAIL

[`RealRows.System`](../../Orchard/StripSystem.lean) assigns each pivot
one list of partner sets. Each partner set must lie on a full cubic with
the pivot. The holes are the actual uncovered points. A support has
strictly fewer partners than its total original occupancy. A pivot
outside a line-free target cubic has at most nine target points on
each supporting cubic. A union of two lines has at most twice the
actual longest determined line size.

`System.upper` gives $T(S)\le F(|S|)$ at $|S|\ge1400$ if a system
has the stated price-eight budget, passes the smooth-complement tests
and classifies the remaining reducible supports. The stronger
[`System.upper_of_classified`](../../Orchard/CubicUpper.lean) proves the
smooth tests from a real violation, leaving the budget and classification. It derives the
[tail cover](../../research/triples/orchard_tail_bridge.lean) on that
same system.

[The path version](../../Orchard/StripCover.lean) removes that
classification assumption. A [path](../../Orchard/StripPaths.lean) has
at least ten partners in whole regular triples through its pivot.
It comes with four or more original row points on a common supporting
cubic, including the pivot. On each other row one can choose a regular
shifted pair avoiding any prescribed central direction.
[Factoring a line](../../Orchard/ConicFactors.lean) leaves a nonzero
quadratic. [The classification](../../Orchard/StripFactors.lean)
uses the avoiding pairs and the [intersection bounds](../../Orchard/ConicSections.lean).
Two lines give at most twice the maximum line length. With one
partner of every central pair on one fixed line, a mate count gives
the same bound without specifying any second line.

For a line-free conic the [secant and high-line counts](../../Orchard/ConicBound.lean)
control its population and the pivots lost to high lines.
[The conic tests](../../Orchard/ConicCover.lean) count at most six
eligible partners on each strip. These tests apply to the actual
list at each pivot. `System.upper_of_paths` therefore needs just
`c.Paths` and `c.Budget` on the same system for $n\ge1400$.
The [ordered row data](../../Orchard/StripRun.lean) encode the
incidences obtained from the [real arrangement](ARRANGEMENT.md).
[Ordered runs](../../Orchard/ArrangementRuns.lean) now yield these paths.
The [joint price and integer minimum](WHOLE.md) cover the whole
range from 1,400 without needing this particular `c.Budget`.

## D3-ARC and the spectral region

For a finite abelian group, [character orthogonality](../../Orchard/SpectrumFourier.lean)
gives the second moment of the character sums on a finite subset and
the cubic moment counting completions. For a nonempty proper subset of
size $u$ in a group of order $h$, some nontrivial character has
$$
u(h-u)\left(u-\left|\sum_{x\in B}\chi(x)\right|\right)\le hD.
$$
[The semicircle argument](../../Orchard/SpectrumArc.lean) uses a real
function preserving all equal pair sums and proves constancy under
the row condition $3b<|A|$. A principal argument on a rotated open
semicircle would give such a function. This supplies the
[reflection bound](../../Orchard/SpectrumEstimate.lean).
After [refilling the hull](../../Orchard/SpectrumHull.lean), the
spectral inequality is $70D(u+r)\ge ur(70u-99d)$.

[The trimming step](../../Orchard/SpectrumBudget.lean) starts with the
same defect relation and counts failures and holes on the same retained
part. [`spectrum_linear_upper`](../../Orchard/SpectrumUpper.lean) handles
$239k+10200\le70m$, $k\ge1$, with the stated restoration assumptions.
They include `RestoredCounts` and `SpectrumCounts`. The latter fixes the
actual defect relation on the retained set. `ProjectiveCubic.restore_counts`
derives both inputs, so `spectral_cubic_upper` only requires the cubic
and the size condition. The angular argument at 75–89 uses the projection proved below.

### Short arcs at 75–89

[The angular budget](../../Orchard/ArcBudget.lean) records the ambient
degree parity and total, the internal defective pairs, and failures
that use a matching through an exterior point.
[The coset](../../Orchard/ArcCoset.lean) generated by the low-loss
pivots contains all but at most one label under the `Frame.Ready`
conditions. For a finitely generated group the [character proof](../../Orchard/ArcCharacter.lean)
uses either a nonzero integer coordinate or the finite moment bound.
[Translation back](../../Orchard/ArcSpectrum.lean) gives a nonconstant
unit label on the pivots, conditional on `ArcMarked` in the finite case.
The label respects the required pair sums and triples. The
[argument bounds](../../Orchard/ArcAngles.lean),
[cosine calculation](../../Orchard/ArcCosine.lean) and
[low-degree representations](../../Orchard/ArcRepresentations.lean)
prove [`ArcBudget.short`](../../Orchard/ArcShort.lean). All pivot
arguments differ by strictly less than $\pi$ under its hypotheses.
This includes the second cosine test used when the simpler test fails.
[The real input](../../Orchard/ArcRealShort.lean) now produces this
short arc for a real violation in all 58 designated size pairs.
It uses the actual smooth labels, the [ambient budget](../../Orchard/ArcRealBudget.lean)
and [exterior matching](../../Orchard/ArcRealMarked.lean).
One hypothesis, `ArcProjection`, supplies `Frame.Projection` for
each completion-closed finite coset retaining at least 59 labels
and missing at most one. The second count in that projection is
the number of exact triples with two retained originals.

Given an [arc window](../../Orchard/ArcWindow.lean), the two endpoint
and remote degree estimates imply [the charge](../../Orchard/ArcCharge.lean).
A [common partner](../../Orchard/ArcCommon.lean) can first be located
by losing both missing rows and up to three times the number of omitted
labels. Its two reflected completions force the two endpoint phases.
The sets of omitted labels reflecting back inside at each endpoint
are then disjoint. This saves one copy of the omitted count and
gives the three fibre lower bounds in `ArcWindow.named_sizes`.
This result assumes the window, angular budget and strict inequality
on the common count. The next step supplies these conditions using the checked frame.

The two multiplication estimates alone cannot provide the required
small-fibre cyclic projection. In the [abstract order-75 example](../../Orchard/ArcCounterexample.lean)
$\mathbb Z/5\times\mathbb Z/15$, doubling is injective and tripling
has fibres of size at most three. Every homomorphism to a finite cyclic
group has image in the 15-torsion subgroup, of size at most 15. A fibre
therefore has size at least five. This example concerns the proposed
abstract implication. It makes no assertion about realizability on
a real cubic.

### From the short arc to the integer alternatives

[The completed chord pencil](../../Orchard/ArcRealPencil.lean)
uses homogeneous smooth representatives, so a third point at
infinity is permitted. The [window](../../Orchard/ArcWindow.lean)
and the midpoint estimate give the omitted count and endpoint
price in the integer test. The common phase lies either at one
endpoint or strictly inside. [The endpoint proof](../../Orchard/ArcEndpoint.lean)
handles both orientations. In the two-fibre case [the last extra
success](../../Orchard/ArcEdgeFree.lean) would give three equally
spaced phases, contrary to the character test. [The interior
proof](../../Orchard/ArcInnerDegree.lean) charges the full degrees
of omitted and intermediate labels. [`ArcBudget.pattern`](../../Orchard/ArcPattern.lean)
now gives the complete integer pattern. The [real theorem](../../Orchard/ArcUpper.lean)
applies to every designated size pair under `ArcProjection`. For
larger smooth sets the quarter theorem supplies the upper bound.

### The ordered-path interface

For a fixed completion-closed coset $P$ and an exterior original $E$,
mark each line through $E$ containing at least two distinct smooth
labels of $P$. The [real containment](../../Orchard/GridReal.lean)
places each relevant exact triple on such a line. An original at a
singular point of the cubic cannot lie on a secant of two smooth
points. Only exterior points off the curve need a projection.

[`GridLaws`](../../Orchard/GridUpper.lean) asks for two facts whenever
at least 59 smooth labels are retained and at most one is omitted.

* [The ordered paths](../../Orchard/GridWalk.lean) have at most three
  terminal marks. They use a common translation step, two positive
  jumps per gap and the associated third path. The required separation
  concerns the recorded half-open portions of the paths.
* An ordered pair of distinct sites with a common direction is in
  the pencil relation. The intersection of this relation with its
  translate by $(a,b)$ has at most six elements unless $a=b$ and
  $3a=0$.

Let $i$ be the sum of the two positive jumps in a gap. [Counting
sites](../../Orchard/GridPacking.lean) gives twice the total cost
plus the number of terminal marks at most $|P|$. The
[two possible orders](../../Orchard/GridReadings.lean) of a gap
give distinct ordered readings. For $3i<|P|$ the period condition
excludes the exceptional translate, so there are at most $3(i-1)$
gaps of cost $i$. The [pencil list](../../Orchard/GridCode.lean)
and [global count](../../Orchard/GridTotal.lean) convert these
inequalities to the existing integer tests. Thus
`ProjectiveCubic.large_grid_upper` consumes geometric information
at individual exterior points. The next proof supplies the needed numerical
bound directly for every exterior original.

### A finite-grid alternative by mean values

The [pencil argument](../../research/triples/pencil-mean.md) uses
a differential invariant of the real cubic. [Local homogeneous lifts](../../Orchard/PencilVelocity.lean)
define tangent rate independently of a change of scale. Reflection
reverses rate. [Translation](../../Orchard/PencilTranslation.lean) preserves
it by choosing two auxiliary reflections where the secant formula is
regular. [Unit paths](../../Orchard/PencilUnit.lean) are unique on their
common interval given a common start. For a finite set closed under third
intersection, [every consecutive step](../../Orchard/PencilSites.lean)
therefore has a common length. [The point count](../../Orchard/PencilSiteCount.lean)
gives the length of an injective unit-speed arc whose endpoints belong
to the grid in terms of its interior sites.

An exterior point supplies [axes for a pencil](../../Orchard/PencilAxes.lean).
On a three-root interval the [velocity relations](../../Orchard/PencilSpeed.lean)
determine a ratio from the roots. For jumps of prescribed sizes the
[mean value theorem](../../Orchard/PencilMeans.lean) forces a direction
in the open gap at which the ratio equals the ratio of the jumps.
[The test polynomial](../../Orchard/PencilRatio.lean) is nonzero and
has degree at most six. Disjoint open gaps give distinct directions.
[Summing the costs](../../Orchard/PencilTotal.lean) applies this estimate
to a walk equipped with these data. [The ordered roots](../../Orchard/PencilChains.lean)
give at most three chains. [Joining the marks](../../Orchard/PencilConnection.lean)
uses primitives continuous at the limiting sites. [Site packing](../../Orchard/PencilPacking.lean)
and [the chart count](../../Orchard/PencilChartTotal.lean) cover the
endpoints and multiplicities.

For a finite completion-closed grid $P$, let $d$ count directions
from an exterior point off the cubic that meet two distinct sites.
For every integer $t\ge2$ [the resulting bound](../../Orchard/PencilBound.lean)
is

$$2td\le |P|+6t-3+t(t-1)(t-2).$$

Taking $t=5$ gives $10d\le |P|+87$. One can round down at each
exterior point before summing. The [angular theorem](../../Orchard/PencilProjection.lean)
`Orchard.angular_cubic_upper` uses the real projection, group and
character inequalities. It assumes a full cubic with no line component,
$75\le n\le89$, and $m$ at least [the listed start](../../research/triples/orchard_fibre_bound.lean).

| $n$ | 75 | 76 | 77 | 78 | 79 | 80 | 81 | 82 | 83 | 84 | 85 | 86 | 87 | 88 | 89 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Minimum $m$ | 61 | 60 | 62 | 62 | 64 | 63 | 67 | 66 | 68 | 70 | 70 | 72 | 73 | 74 | 74 |

These thresholds count smooth originals. The result leaves the
smaller smooth populations open at each size.

## Additional angular ranges

Let $m$ count smooth originals on a full cubic without a line component,
and $k=n-m$. This convention counts any singular original in $k$.
[The real pattern](../../Orchard/ArcRangeReal.lean) follows from
the pencil projection, closed grid and finite spectral estimates.
[The residual test](../../Orchard/ArcRangeRefine.lean) checks only the
interval of omissions between its geometric lower bound and charge
ceiling. The theorem proving that these checks suffice also covers
the endpoint alternatives.

* [At sizes 90 through 323](../../Orchard/ArcRangeWide.lean) it suffices
  to have $m\ge3k+14$ at even sizes or $m\ge3k+21$ at odd sizes.
* [From 282](../../Orchard/ArcRangeReal.lean) it suffices to have
  $k\le62$. Above the finite test range the existing $4k+14$ bound
  suffices under this hypothesis.

For the first statement the remaining
[finite rows](../../Orchard/ArcRangeBand.lean) check
$\lfloor(n-14)/5\rfloor<k\le\lfloor(n-b)/4\rfloor$ with the indicated
offset $b$. For the second they check the
[smaller interval](../../Orchard/ArcRangeSmall.lean) ending at 62.
The statement `angular_price_upper` with 118 exterior points has an
additional price hypothesis. The two bounds above do not use it.

## Interior and exterior pivots on one curve

There is also a different count for every [system of strips](../../Orchard/MixedPrice.lean).
An exterior pivot must pay $\lceil8m/9\rceil$. At a smooth interior
pivot, a strip on a different cubic contains at most eight other
smooth originals. A strip on this cubic costs eight and the other
exterior partners can be paired with distinct interior partners,
except for triples with two exterior originals. Let $T_2$ count
exact triple lines of the original set with exactly two such partners.
The [exact count](../../Orchard/MixedSmooth.lean) gives

$$
\lceil8m/9\rceil k+m\min(m-1,k+8)\le J+2T_2\le J+k(k-1).
$$

Every exceptional triple is counted at its unique interior pivot in
both directions. The distinction between smooth and singular originals
is essential here. In a violation of size at least twelve the same
$J$ can be chosen with [the bound in terms of defects](RIMS.md).
