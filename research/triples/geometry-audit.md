# Audit of the proposed continuous range

## What a successful check establishes

The real statement concerns distinct points and lines containing
**exactly** three of them. A line containing four originals contributes
zero. The [entry module](orchard_75.lean) applies to integers and
finite incidence data. It proves that the numerical alternatives in
its input cannot occur. To use it one must derive those alternatives
from every real configuration that violates the formula. A separate
hypothesis supplies the lower witness in that Std interface. The
[Mathlib construction](../../Orchard/Lower.lean) now proves its existence
independently for positive sizes. The upper-bound claim is conditional
on that reduction. This audit is a review of the derivation and a set
of reproducible checks, without independent peer review.

| Step | Evidence in this directory | Remaining obligation |
|---|---|---|
| Lower bound | [Real construction](../../Orchard/Lower.lean), [chart](../../Orchard/Chart.lean), [trigonometry](../../Orchard/CyclicPoints.lean) and [exact triples](../../Orchard/PairCount.lean) | Proved separately for every positive size. The upper reduction is independent. |
| Local strips and crossings | [Index check](audit_geometry.py), [ray and cut tests](audit_stars.py) | Incidence, distinctness, coverage and order of genuine neighbors in an arrangement |
| Ordinary centers | [Rational corner checks](check_corners6.py), [polynomial expansion](check_pentagon.py), [independent Sylvester comparison](audit_pentagon.py) | The classification of geometric cases, placement of the two rings and disjointness of the credits |
| Integral cubic and coset | [Finite relation counts](orchard_losses.lean), [uniform](orchard_uniform.lean), [near](orchard_near_proof.lean) and [augmented](orchard_augment.lean) inequalities | Group law, closure, projections, Melchior and reinsertion on the real set |
| Per-curve profiles | [Integer allocations](check_six.py), [reverse flows](audit_range.py), [joined](audit_chain_profiles.py) and [grid](audit_mesh_profiles.py) checks | Real paths give the prescribed integer entries. The allocations are outside the Lean proof |
| Incidence inequality | [Weights](orchard_weights.lean), [second moment](orchard_incidence.lean), [removal](orchard_reserve.lean) and [matrix input](orchard_reduction.lean) | Construct one common incidence family and bound all of its price bills |
| Real variable and size coverage | [Scalar lemma](orchard_scalar.lean), the thirteen reports in the [reading guide](README.md), and [the infinite tail](orchard_all.lean) | The scalar estimates require the listed hypotheses. The tail uses a line cap and two cover inequalities |

### What is actually passed to the entry theorem

For the matrix branches a single list of rows, columns, sizes and
zero-one entries must work at all required prices. Each row is a
distinct integral cubic. Its columns are the original points, with a
one for each smooth original on the cubic. Overlap is at most nine by
Bézout, even if one of the two cubics has a singular original. A family
of curves of size at least 12 is finite since any ten originals in one
such smooth set determine at most one integral cubic. The empty family
is allowed. If a reference size is larger than $n$, only the cardinality
bound on the columns is weakened.

At 75–79, [the three alternatives](threshold-75.md) use the
[incidence and angular interface](orchard_path_scan.lean).
The middle range singles out positive secondary rows. Their
[overlap bound](orchard_overlap.lean) follows from a binary matrix.
The [class total](orchard_path_pack.lean) uses external potentials
for single pieces and for sets of classes. The [segment calculation](orchard_segment.lean)
checks literal rank sums after the projection and matching bounds.

At 80–89, [the four prices](threshold-80.md) use one stock of
pieces with at least eight vertices and an interior star. For 17
larger sizes the [angular argument](fibres-80.md) instead applies to
one cubic with no maximality condition. The [order comparison](orchard_fibre_bound.lean)
starts from the cut counts and a list of projection gaps. The
[arc scan](orchard_fibre.lean) rules out both positions of the common
label given the reduction from the character argument.

At 90–119, the [sector completion argument](threshold-90.md) uses
[the same incidence family](orchard_close_bill.lean) as at 120.
The new local inequality uses the whole allowance for nontriangular
corners, including high corners and surplus from longer faces. The
[kernel scan](orchard_close_scan.lean) checks all sizes and closed
intervals as well as the loss table. The arithmetic of a complete
closed grid uses the numbers of its tangents and flexes as inputs.

At 120–179, the [short-triangle proof](threshold-120.md) starts its
family at twelve. The [input](orchard_fan_bill.lean) has one stock
of pieces per curve, their class partitions where needed, and an
aggregate local inequality for each price. Its finite cost hypotheses
are [one-step inequalities](orchard_fan_pack.lean) and the final
one-dimensional upper test. Only the primary curve needs the
[additional cut input](orchard_deep_cut.lean). The [interval scan](orchard_fan_scan.lean)
and [exclusion](orchard_fan_exclude.lean) combine the costs and the
same matrix at every price. The all-smooth and quarter alternatives
are used separately.

At 180–191, the [five-column entry](orchard_180.lean) takes the
[smooth](orchard_branches.lean) or [quarter](quarter.md) alternative,
a [single family with signed prices](orchard_five_bill.lean), or the
[path and translation conditions](orchard_bridge_gap.lean). The
latter include bounds at the listed support endpoints for every
eligible chain count. The family includes sizes from 25. The external
calculation of the short degree records is an input, as are the fees
of the two padded label models.

At 192–203 the family also includes sizes from 25. In the smaller branches the
[raw counts](orchard_blend_bill.lean) supply the signed payment for the
chosen price and the chain bounds on each row. Lean constructs the
positive bill from them. In the larger branches the [local prices](orchard_rays.lean)
take actual path counts, first-row demand capacities and neighbor
counts as inputs.

The hypothesis called `Bill` in the earlier intervals requires the permitted removal, the
remaining positive profile terms, their size bounds and enough total
payment at the indicated price. The lower bound on this payment is a
real obligation of the proof. The weight, incidence parameter, its
denominator, the choice of a failing scalar row and the numerical
contradiction need no external witnesses. At the direct corners the
input instead contains the appropriate sums of two systems of cuts.
At $n\ge1400$ it consists of the three inequalities in
`TailInput`. The separate Lean lemmas about components and costs
do not, by themselves, build a matrix or a bill from real points.

The [smooth branch](orchard_branches.lean) joins the all-smooth and
uniform cases to the density, augmented and near alternatives above
239. The diagonal analysis supplies the remaining large smooth sizes
through 239. These inputs include numerical forms of the loss gap or
of the estimates on a retained coset. The reduction must yield one
of the stated alternatives from actual translations and prove all of
its assumptions. The entry theorem now calls each numerical exclusion.

## Geometry reviewed at the transition points

1. **Strip formation.** Use the [four-row construction](../../docs/descent/one-sided-strips.md)
   with the eight-imply-nine incidence lemma of
   [Green and Tao, Lemma 4.3](https://arxiv.org/pdf/1208.4714#page=27).
   With signs $p_i,q_{-j},r_k$ the seven local triples obey $i-j+k=0$.
   A center and its six triangular sectors supply the six sides of
   the neighbor hexagon. Two distinct sides use two central supports
   each and therefore share a support. A coinciding side line would
   either meet this support twice or identify consecutive rays at a
   common vertex. This explains why distinctness is local. The
   four seed row supports are distinguished by their consecutive
   intersections on $r_3$. At the fifth column there are already
   disjoint shifted pairs $(1,3),(2,4)$ for the second row. They allow
   one exceptional column in the reducible factor argument.
   The checks cover 14 hexagon templates and 15 avoiding-pair tests.
   At a change of side the outer support is recovered locally. No
   global orientation of a projective line is assumed.

2. **Assignment and crossing.** Mark all opposite conflicts, including
   doubles, and keep the same proposals for both systems. The
   [extension](overlap.md) changes depth alone. Assign only original
   interiors to the six-direction count. At a G vertex a deep and an
   interior pivot share the nine central and adjacent points. The
   [tenth point](../../docs/descent/crossing-968.md#crossing-lemma) is obtained by the
   outer row on the other pivot at the apex towards the deep pivot.
   The next partner on that deep pivot is distinct from its two first
   rows and central partners in the three central columns. The index
   check tests all 12 choices of ordered families and sign. One
   integral cubic suffices for the Bézout comparison. If both are
   reducible the paths are paid by the reducible term instead.

3. **Local account.** The [six-direction proof](six.md) distinguishes
   a triple with no deep pivot from one with a missing assignment.
   The [singleton argument](whole.md#the-unused-part-of-a-transverse-singleton)
   prevents a depth claim at a transverse D-G-D. The ordinary-center
   cases use the [adjacent ordinary argument](../../docs/descent/ordinary-gaps-858.md),
   [two opposite centers](../../docs/descent/quadrilateral-1022.md) and
   [three ordinary corners](../../docs/descent/corners-948.md).
   For 264–266 the [opposite skipped path](credit.md) has four choices
   of enclosing cuts. A possible credit pointing into that path would
   need a D within three edges, whereas the nearest possible D is at
   least four away. For 213–263 the two isolated letters with an
   exceptional neighbor can make at most one consecutive-D reservation.
   The [pentagon lemma](pentagon.md) is needed only in the last
   ordinary case. The integer tests compare the determinant in the
   quotient by $U^2-U+d^2(d+1)$ twice. The second proof uses the
   degree bound 140 and 141 distinct arguments. These tests establish
   the identities for the displayed coordinates. They do not decide
   which projective incidences an arrangement has. For 255–257 the
   [one missing ray](threshold-255.md) proof can charge a further
   $3/2$ to a regular vertex with a single isolated D neighbor. Verify
   that both ends of the failed sector propose when both are of type A,
   so its two-letter block accepts one. This is the only place where
   that calculation needs the block's actual acceptance. At 252–254 the
   [new payment](threshold-252.md#unused-singleton-ends) uses an unclaimed
   singleton end and checks the separate cost of a double designation.
   Acceptance at a split block can still pay the two A ends of a face.
   At 249–251 the [two-loss argument](threshold-249.md#one-or-two-affected-blocks)
   also uses the isolated ray at the intervening vertex. Its G neighbor
   must have a singleton before the reservation there can be removed.
   Check the full side of a consecutive pair when the shared apex is D.
   For [246–248](threshold-246.md), verify the four outer equations with
   regular middle neighbors, and distinguish the two possible uses of a
   free singleton end. At a regular vertex with two opposite failures
   the two ordinary apices can have paired exterior requests. Check the
   order of the five vertices on each support and that the released
   allowances are used only at this pair. The [local tests](check_paired.py)
   check inequalities under these incidence assumptions.
   An additional [quadrilateral lemma](ring.md) uses a projective
   frame for the whole face and the cyclic order of the first two rings.
   The [ordered-ring proof](orchard_ring.lean) starts at the corner
   identities and strict inequalities. At [237–239](ring-payments.md)
   verify each singleton transfer at the split vertex and verify that
   an unproposed single on a wholly flagged support still has the
   required spare. The [endpoint tests](check_ring_rates.py) include
   the additional reserve at each failure. At [234–236](short-payments.md)
   check the second edge after an isolated rejection and distinguish
   an actual arrival from a possible one. The [two-edge checks](check_short_rates.py)
   retain the failed-join allowance and price the other end of an
   apex request on the same face. At [231–233](exposed.md), check
   that each ordinary payment uses a distinct triangular sector, that
   the two D rays identify exactly one transfer at a missing shared
   apex, and that the neighboring split has a separate source of funds.
   The [independent replay](audit_exposed.py) tests the allowed slot
   costs without assuming a geometric realisation.
   At [228–230](two-sided.md) check the rays on both sides of a
   singleton. When both proposals are active, the fourth apex is
   shared. Verify its four consecutive G letters, the identification
   of the opposite apex and the absence of another claim on either
   internal end. The [two-sided check](audit_twins.py) tests the
   competing charges after these identifications.
   For [240–242](threshold-240.md#a-saving-at-every-four-letter-block)
   check which system skips the middle endpoint, and which token can
   release its spare when it is inactive. At the intervening split
   corner verify the missing arrival before removing its half price.

4. **Cubic labels.** In a [class](labels.md) the step is unsigned
   until a sign is fixed for the whole class. It is read off the same
   [hexagon](../../docs/descent/merging-research.md#steps-and-labels) from each pivot.
   Incomplete runs can be cut at a hole. A complete orbit cannot be
   cut there. With two complete orbits the
   [projection and determinant argument](../../docs/descent/oval-review.md) uses an
   original off the cubic. This exists even if the proposed full
   cubic has one singular original, by the one-point complement
   exclusion. On the oval the tangent direction at a pivot is occupied
   by its distinct reflected partner. The sign cannot pass through the
   external direction inside a consecutive path. Repeated occurrences
   of a pivot may have different colors. With three distinct cosets,
   the [two-run size bound](tangent.md#two-separate-incomplete-runs)
   uses five intervening positions and permits one to be the pivot.
   For the [near-complete grid](mesh.md), fixed orbits are treated
   separately from occupied pairs. The checks cover 4,284 grid bounds
   and 298 folded lists. For [intermediate overlap](threshold-252.md#what-intermediate-overlap-does-to-a-class)
   verify the fixed integer sum on each path in an incomplete orbit.
   The [block induction](orchard_sparse.lean) uses these counts as
   assumptions. The [independent bound](audit_sparse.py) counts the
   possible sums directly. The [next counting step](threshold-249.md#a-restriction-from-an-intermediate-overlap)
   treats one large incomplete run, two dense orbits, and a class of
   two complete orbits separately. The [energy proof](orchard_density.lean)
   assumes Cauchy for completions inside the coset and in its holes.
   For [two short runs](threshold-240.md#two-incomplete-runs), verify
   that the complete-orbit pivot keeps an integer sum throughout the
   path. The two incomplete ranks and that sum count different entries.
   The averaging and grouping still require the real cubic reduction.
   For [213–215](threshold-213.md), [216–218](threshold-216.md),
   [219–221](threshold-219.md),
   [222–224](threshold-222.md) and
   [225–227](threshold-225.md),
   the [ranked estimates](ranked.md)
   use the actual order of three positions on incomplete runs. Verify
   that different large pairs of complete orbits would require more
   original points than are present. The [forward](check_ranked.py)
   and [reverse](audit_ranked.py) checks use all 23,605 label models.
   In the [folded projection](folded.md), verify the order of the
   theoretical directions, the existence of an odd-component pivot
   and the distinct gap charged by each nonconsecutive pair. Check
   the averaging over a whole coset of translations and the row
   failures at self-pairs. The [population tests](audit_fold.py)
   retain the three orbit sizes. The [width comparison](orchard_fold.lean)
   uses their two smaller sizes through their sum.
   The [off-diagonal estimate](orchard_diagonal.lean) takes as input
   the finite operation and translation identities. At [237–239](threshold-237.md)
   [234–236](threshold-234.md), [231–233](threshold-231.md)
   [228–230](threshold-228.md), [225–227](threshold-225.md),
   [222–224](threshold-222.md), [219–221](threshold-219.md),
   [216–218](threshold-216.md) and [213–215](threshold-213.md),
   the large-cubic alternative includes the cross nontriples and the
   reduction either to an intermediate overlap or to a retained coset.
   In the latter case the energy input subtracts both ordered cross
   rectangles before checking reinsertion.

5. **Summation.** Joins share a first row only when a transverse
   triangle is present. A [failed join](chains.md) costs up to six
   directions, paid once from the two opposite failed sectors.
   Each four-direction end deduction is applied to the chosen chains.
   In [mixed counts](mixed.md) a pure end blocks recognition and its
   inward ray can be counted at most once. The systems have the same
   price-independent cuts but can have different path counts.
   At [213–215](threshold-213.md), [216–218](threshold-216.md),
   [219–221](threshold-219.md)
   and [222–224](threshold-222.md)
   check that the short path used by
   the [opposite cut](opposite.md) has no competing credit. Verify
   the two selected pivots on every cross pair and the distinction
   between pivots and paths in the [joint payment](joint.md).
   Take positive parts in each system, then average. Preserve the
   extra half-unit when a budget is odd. In the repeat-charge tables
   use separate hulls on $j\le a$ and $j>a$.
   For 213–221 check the [ordinary triangle](flanks.md) in both
   affine charts. The outer intersections require the triangles
   at the interior neighbor. Verify the priority for accepting a
   proposal, the unused ends of each singleton, and the separation
   of [the new credits](flank-prices.md) from the four-D cases.
   Check also that a G cut counted in halves pays the whole
   uncovered column when both incident paths are skipped.
   At 213–218 inspect [the paired apex requests](relays.md).
   Verify the shared cost at an untouched regular neighbor, the
   allocation of each fee to its own double request and the single
   use of a duplicate payment at two transverse singletons.
   At 213–215 check the arc choices at the [quadrilateral edge](forced-edge.md)
   and the [payments](edge-prices.md) for paired and unproposed
   flags. Check the tie at a two-letter recipient with an ordinary
   apex. In the [direct comparison](threshold-213.md#restoring-the-cross-pairs)
   keep the cross nontriples in the count of internal partners,
   once in each system. In that block the secondary population calculation
   starts at 87 exterior points.
   At [228–245](threshold-243.md#split-off-one-class) the chains with
   just one complete orbit need a closed coset. Check the completion
   relation from one actual triple before using the zero-hole margin.
   The [class proof](orchard_isolated.lean) uses this margin, the
   per-class rate and the bound for an incomplete or repeated orbit
   as explicit hypotheses. It retains distinct path counts in the two
   systems through the comparison of the shared pure budget.

## Additional checks for 75 through 79

* To reduce a real violation to [Input75](orchard_75.lean), choose
  the same family and largest smooth size before choosing a price.
  For a middle row supply a positive-secondary submatrix and prove
  its individual bills. Verify that omitting nonpositive terms can
  only raise the amount used in the local inequality.
* For [class charges](path-bounds.md), prove that every retained
  piece belongs to one class, the expanded triples of different
  classes are disjoint and the two-class bounds cover different
  steps as well as equal steps. Check the pseudoline and oval
  occupancy estimates including the three zeros shared across arcs.
* Connect ordered [real segments](segment.md) to their arithmetic
  pattern. Check the lifts in different intervals, the punctures
  on the normalization, and the six exceptional gaps across both
  sectors. The character sum and the [angular pattern](fibres-75.md)
  still need their real interpretation. The largest endpoint exception
  uses a missing point of a translated coset.
* The numerical checks do not construct real configurations.
  The [real cyclic witness](../../Orchard/Lower.lean) is available. A
  formal maximum theorem still needs the reduction for all the earlier ranges.

## Additional checks for 80 through 89

* Check that the [boundary deductions](polyfan_curve.md) pay for
  every live vertex without an interior star and that the two
  chains at the prohibited pair of regular vertices have distinct
  endpoints. Review the [ordinary corner](polyfan_peak.md), including
  the positions at infinity, the two far bits and the disjoint use
  of Euler surplus. The [polynomial check](polyfan_peak_coordinates.py)
  verifies identities but does not certify the real orders.
* In [the large-cubic alternative](fibres-80.md) check the passage
  from low-failure rows to a closed coset and the two separate
  defect counts on the retained set. The finite-group argument needs
  the [projection geometry](pencil-grid.md), including singular
  normalisations and limiting tangencies. Both groups need a
  character nonconstant on the good rows. Verify the number of
  outside rows with two incidences, the common-partner deletion
  and the endpoint test when the outside set has label $-L$.
* The [cost calculation](curve_bills.py) and [independent inversion](audit_curve.py)
  use the same label ceilings as at 120. Check the use of at least
  eight vertices in each class and the two-circle alternative with
  no expansion. The quarter bound still requires at least 70 smooth
  originals even when the complement is very small.

## Additional checks for 90 through 119

Use the checks at 120 below for the common geometry and label
partitions. The following changes need separate review.

* In [the sector argument](polyfan_close.md) the eight points must
  lie on one cubic before deleting any ears. Verify distinctness of
  the nine points in the missing-intersection case and the line
  factor obstruction even on a reducible cubic. Check both the
  ordinary and high possibilities for the vertex opposite the run.
* Review the use of Euler surplus in the opposite-corner count,
  the far failure bit in the cold test, the correspondence of
  [paired flags](polyfan_80.md) and the two contributions at a
  marked edge. The two [orientation](polyfan_close_audit.py)
  [audits](polyfan_80_audit.py) check inequalities on the allowed
  words. Geometric completeness and cancellation still require proof.
* In the [curve budget](threshold-90.md#a-closed-grid-bound), a
  full pair with PQQ alone need not be closed. Check the tangent
  count only after closure is known. Review the [translation input](deep-cut.md)
  for the new cut sizes and the [independent cost calculation](audit_close.py).

## Additional checks for 120 through 179

* Review the [fixed twelve supports](polyfan_cubic.md), including
  distinctness, smoothness and propagation from a shared edge.
  The [local coordinates](orchard_polyfan_sign.lean) check some
  identities of the [polygon tests](polyfan.md). The order of real
  rays, forced triangles and the two sides of a sector need geometric
  review.
* For the [star calculation](fan-stars.md), check the simultaneous
  ear deletion, the treatment of two-face components, the mark
  assignments and the distinct offers in the cold and hot tests.
  The [full orientation check](polyfan_local_audit.py) reads only
  the prices. The [reducible charge](polyfan_split.md) uses one
  chosen line factor per piece.
* Check the [immediate-neighbour argument](fan-labels.md) on each
  real component and the empty gaps at the projection pivot. An
  expanded triple must determine its class even at segment ends.
  The PQQ alternative instead uses the determinant orientation and
  a path lift. It has no expansion charge.
* Review the two translation rectangles and the restoration in
  [the loss bound](deep-cut.md). The [independent audit](audit_120.py)
  checks the incidence intervals and uses [an inverted partition
  calculation](audit_fan_bills.py). The partitions share a total
  vertex count. The two lists of parts can differ.

## Additional checks for 180 through 212

* At [180–191](threshold-180.md), check the same [five-column
  assignments](five-count.md) in both counts. In particular remove
  the path paying for an opposite middle cut, include both first
  rows even at ends and keep the fifth column in the folded projection
  and empty-gap arguments. At a coassigned pair the third pivot
  need not be assigned. Check label colours at that actual column.
  In the large branch check the two adjacent columns at a recognized
  heavy triple, then the injection of shifted triples into sectors
  of pure exterior vertices. The [local tests](check_five.py) and
  [independent sizes](audit_180.py) use the counts after these steps.
  The [regional argument](quarter.md) needs an actual subgroup,
  the retained energy count and reinsertion on the real set.
* At [192–203](threshold-192.md) retain the price of every long path
  in the two complementary systems. Check that skipped paths fund
  the credits and that each assigned direction is used only once
  per pivot. When a recognized reducible direction has a nonrich
  target, the charge to that target uses its own assigned path.
  For mixed coverage, check the two first rows at each end and the
  limit of four pure exterior ends. For the large curve, check the
  triangles on the two sides of an exterior edge, the distinct
  first-row positions, and the assignment of a single missing ray
  at a path end. These are geometric obligations of the new bounds.

* At [210–212](threshold-210.md), check the payment from the far side
  of a quadrilateral and the two possible enhanced rejections. The
  allowance 4450 is used only through 129 positions. A complete pair
  of order 65 requires 130 and gives 4466 at price 38.
* At [207–209](threshold-207.md), distinguish the transfer from an
  ordinary neighbor from the larger payment at a special center.
  Check the sum of actual cover bills on the two systems and the use
  of one cheaper system in the translation argument.
* At [204–206](threshold-204.md), compare [two inward rays](contacts.md)
  only on a cubic that is already fixed. Verify both sectors when the
  rays are separated, assignment at shared ends and the new label
  padding before using the [contact prices](check_contact.py). On
  a pair of complete orbits, check the tangent direction and the
  occupancy of open gaps on both components. The same pair must
  control both systems in [the dual comparison](orchard_contact_charge.lean).
  Check the two different uses of the original path count and the
  chain count. For folded pencils retain two additional endpoints.
* In the unremoved small case, the [integer column inequality](orchard_occupancy.lean)
  and both scalar bills must use the same incidence family. The
  [affine lemmas](plane.md) now supply the pair bound and smooth
  eight-point closure given the equations. Selecting the real
  equations, smooth originals and their payments still needs proof.

## Corrections found in the review

* The complementary count, with $D_R$ denoting **failures** in the
  set of holes, is $D_B=ur-D_R\ge r(u-r)$. The previous plus sign
  would have counted failures as successes. The
  [corrected historical argument](../../docs/descent/descent-376.md#a-translation-estimate-using-symmetry)
  uses a separate energy estimate. The main argument uses the
  [two disjoint rectangles](uniform.md) and the verified inequality.
* The clean-pivot loss at price 36 has maximum 306 at two residual
  paths. A trial value of 225 missed that choice. The
  [component comparison](components282.md) allows 165 at the start
  of the 282 band. The [component audit](audit_components.py)
  rechecks the original inequalities.
* After a largest curve is removed at lower size bound $u$, the
  quadratic in the translated coordinate uses $9(u-9)/u$.
  The coefficient 9 applies only to the case without removal.
  The older numerical routes were corrected as well. The independent
  passes evaluate the original coordinate, including all endpoints.
* The integer bound on the mean number of paths is a floor on **twice**
  the mean after division by nine. For the [scaled cover](threshold-258.md)
  the effective price used in the near test is rounded **up**.
  Separate regular, mixed and direct comparisons have their own
  validity ranges.

No test extrapolates from a random sample. The
[finite checks](verify.py) read every integer in each of their thirteen
subintervals and require an exact concatenation to 75 through 1399.
The first two subintervals include separate angular checks. The first
also requires the middle rows to meet both neighbouring ranges.
The infinite proof is a direct integer argument. The list above is
also a review checklist for the unresolved formalisation of the real
geometry.
