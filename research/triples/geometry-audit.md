# Audit of the proposed continuous range

## What a successful check establishes

The real statement concerns distinct points and lines containing
**exactly** three of them. A line containing four originals contributes
zero. The [entry module](orchard_258.lean) applies to integers and
finite incidence data. It proves that the numerical alternatives in
its input cannot occur. To use it one must derive those alternatives
from every real configuration that violates the formula. A separate
hypothesis supplies the lower witness. The research claim is conditional
on that reduction. This audit is a review of the derivation and a set
of reproducible checks, without independent peer review.

| Step | Evidence in this directory | Remaining obligation |
|---|---|---|
| Lower bound | [Abstract determinant](orchard_determinant.lean), [integer expansion](check_determinant.py) and [count modulo six](orchard_components.lean) | Real projective points, trigonometric specialisation, exact triples and affine chart |
| Local strips and crossings | [Index check](audit_geometry.py), [ray and cut tests](audit_stars.py) | Incidence, distinctness, coverage and order of genuine neighbors in an arrangement |
| Ordinary centers | [Rational corner checks](check_corners6.py), [polynomial expansion](check_pentagon.py), [independent Sylvester comparison](audit_pentagon.py) | The classification of geometric cases, placement of the two rings and disjointness of the credits |
| Integral cubic and coset | [Finite relation counts](orchard_losses.lean), [uniform](orchard_uniform.lean), [near](orchard_near_proof.lean) and [augmented](orchard_augment.lean) inequalities | Group law, closure, projections, Melchior and reinsertion on the real set |
| Per-curve profiles | [Integer allocations](check_six.py), [reverse flows](audit_range.py), [joined](audit_chain_profiles.py) and [grid](audit_mesh_profiles.py) checks | Real paths give the prescribed integer entries. The allocations are outside the Lean proof |
| Incidence inequality | [Weights](orchard_weights.lean), [second moment](orchard_incidence.lean), [removal](orchard_reserve.lean) and [matrix input](orchard_reduction.lean) | Construct one common incidence family and bound all of its price bills |
| Real variable and size coverage | [Scalar lemma](orchard_scalar.lean), the five tables in the [reading guide](README.md), and [the infinite tail](orchard_all.lean) | The scalar estimates require the listed hypotheses. The tail uses a line cap and two cover inequalities |

### What is actually passed to the entry theorem

For the matrix branches a single list of rows, columns, sizes and
zero-one entries must work at all required prices. Each row is a
distinct integral cubic. Its columns are the original points, with a
one for each smooth original on the cubic. Overlap is at most nine by
Bézout, even if one of the two cubics has a singular original. A family
of curves of size at least 42 is finite since any ten originals in one
such smooth set determine at most one integral cubic. The empty family
is allowed. If a reference size is larger than $n$, only the cardinality
bound on the columns is weakened.

The hypothesis called `Bill` requires the permitted removal, the
remaining positive profile terms, their size bounds and enough total
payment at the indicated price. The lower bound on this payment is a
real obligation of the proof. The weight, incidence parameter, its
denominator, the choice of a failing scalar row and the numerical
contradiction need no external witnesses. At the direct corners the
input instead contains the appropriate sums of two systems of cuts.
At $n\ge1400$ it consists of the three inequalities in
`TailInput`. The separate Lean lemmas about components and costs
do not, by themselves, build a matrix or a bill from real points.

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
   least four away. For 258–263 the two isolated letters with an
   exceptional neighbor can make at most one consecutive-D reservation.
   The [pentagon lemma](pentagon.md) is needed only in the last
   ordinary case. The integer tests compare the determinant in the
   quotient by $U^2-U+d^2(d+1)$ twice. The second proof uses the
   degree bound 140 and 141 distinct arguments. These tests establish
   the identities for the displayed coordinates. They do not decide
   which projective incidences an arrangement has.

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
   and 298 folded lists.

5. **Summation.** Joins share a first row only when a transverse
   triangle is present. A [failed join](chains.md) costs up to six
   directions, paid once from the two opposite failed sectors.
   Each four-direction end deduction is applied to the chosen chains.
   In [mixed counts](mixed.md) a pure end blocks recognition and its
   inward ray can be counted at most once. The systems have the same
   price-independent cuts but can have different path counts.
   Take positive parts in each system, then average. Preserve the
   extra half-unit when a budget is odd. In the repeat-charge tables
   use separate hulls on $j\le a$ and $j>a$.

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
[finite checks](verify.py) read every integer in each of their five
subintervals and require an exact concatenation to 258 through 1399.
The infinite proof is a direct integer argument. The list above is
also a review checklist for the unresolved formalisation of the real
geometry.
