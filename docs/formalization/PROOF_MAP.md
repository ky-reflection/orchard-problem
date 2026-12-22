# Dependencies of the maximum theorem

[Roadmap](ROADMAP.md) · [Ledger](OBLIGATIONS.md) · [Checks](AUDIT.md)

[Reverse strip counting](REVERSE.md) proves the upper bound from 875.
[The two missing sides and the degree count](RIMS.md) close both branches from 986.
They strengthen [the quadrilateral count](QUADRILATERALS.md).
That count refines [joint credits](WHOLE.md), [ordinary crossings](CROSSINGS.md)
and the [directional count](DIRECTIONS.md). The [initial proof](CONTINUOUS.md)
gives the ordered strips and cubic supports.
The sharper target 75 in the diagram includes the remaining ranges.

The arrows below mean that the expression to the right is needed to establish
the goal on the left. The word **open** marks missing mathematical implications.
The leaves and their scopes are indexed in [Geometry](GEOMETRY.md),
[Finite certificates](FINITE.md) and [Small cases](SMALL_CASES.md).

```text
Greatest value F(n) for real S of size n, n ≥ 75
├─ existence of an attaining set
│  ├─ affine chart of distinct homogeneous points
│  │  └─ unit circle identity + injectivity of the angles modulo π
│  ├─ exact three-point lines ↔ distinct triples with sum zero
│  │  └─ cubic_determinant + sine vanishing + uniqueness of completion
│  └─ six orderings per line + repeated-index correction + cyclic_count
└─ upper bound for arbitrary S
   ├─ equalities on point pairs and defects, including all high lines
   ├─ n ≥ 875 → paired forward and reverse counts (proved)
   ├─ n ≥ 986 → two missing sides + mandatory defects + rounded population (proved)
   │  └─ n ≥ 1,107 → quadrilateral charges + rounded exterior price (proved)
   ├─ open for 75–874, real violation → an alternative at that size
   │  ├─ smooth or small complement → real group, translations, restoration (proved)
   │  ├─ angular bands at 90–323 and small complements from 282 (proved)
   │  ├─ deep cut for one cubic → real loss and six directions per inner line (proved)
   │  ├─ angular branch at 75–89 → closed grids, pencil projection, spectrum (proved)
   │  ├─ real arrangement → sign chambers, sides, Euler and Melchior (proved)
   │  ├─ open: sharper charges for stars, pieces, strips, omissions
   │  │  ├─ alternative tail from 1400 → cubic cap and eight-unit cover → TailInput
   │  │  └─ n ≤ 1399 → one finite family and common inventories
   │  │     ├─ neighbor, endpoint, class, component and allocation bounds
   │  │     ├─ direct, overlap or angular alternatives where applicable
   │  │     └─ simultaneous bills → incidence certificate → scalar tests
   │  └─ large-cubic alternatives → loss, character and arc estimates
   └─ exclusion of the assembled integer alternatives: exclude_from_75
```

[Real rows and smooth counts](SMOOTH.md) track the reductions to the
incidence certificate, smooth-complement tests and price-eight cover.
The [real construction](REAL.md) now discharges the entire existence
branch and the affine pair partition. [The defect counts](DEFECTS.md)
connect this partition to the residue budget, local degrees and cuts. [The 19-point obstruction](../../Orchard/NineteenResult.lean)
uses the same line-counting interface. The table describes the required
steps, including those now proved. See [the ledger](OBLIGATIONS.md)
for the status of each step.

## Real inputs and reusable lemmas

| Goal | Starting evidence | Interface and acceptance criterion |
|---|---|---|
| D1-LINE, D1-COUNT | [Definition in the draft](../../README.md) | A pair determines its affine line. Deduplicate as sets of points, then filter by the exact size of the intersection. Prove that no outsider is counted. |
| D1-CHART, D1-TRIG | [`OrchardRange.cubic_determinant`](../../research/triples/orchard_determinant.lean) holds over a grind commutative ring with three unit-circle equations | Choose a linear coordinate nonzero on the finite set. Prove that affine equality means proportionality and a zero determinant is exactly collinearity in the chart. |
| D1-CYCLE | [Construction](../../research/triples/cubic.md) and [`OrchardRange.cyclic_count`](../../research/triples/orchard_components.lean) | Count the distinct ordered solutions using a three-torsion count, then pass to unoriented lines. The integer lemma alone only identifies the resulting expression. |
| D2-BUDGET | [`Orchard.Violates.budget`](../../Orchard/Budget.lean) uses [`OrchardRange.pair_budget`](../../research/triples/orchard_components.lean) | The real equation is $6T+2(O+6y+X)=n(n-1)$, where $X$ sums pairs on lines with at least five originals. A line of size four contributes six pairs to $6y$. |
| D2-ORDER | [Real chamber counts](ARRANGEMENT.md), [order lemmas](../../research/triples/orchard_arc_gap.lean) and [six directions](../../research/triples/six.md) | Real signs, rotation, adjacency, faces, Euler surplus and local propagation. A folded cyclic word requires a geometric lift. |
| D3-CURVE | [Affine results](../../research/triples/plane.md) and [smooth selection](../../research/triples/orchard_smooth.lean) | Construct the equations, distinguish equal curves, include every smooth original, and cover the reducible alternative. |
| D3-GROUP | [Real cubic upper bounds](../../Orchard/CubicUpper.lean), [finite losses](../../research/triples/orchard_losses.lean), [Dyson transform](../../research/triples/orchard_transform.lean), [branches](../../research/triples/orchard_branches.lean) | `star_medial`, `twice_le_four` and `flexes_le_three` establish the group inputs for the two real cubic regions. The angular projection has additional order requirements. |
| D4-LOCAL, D5-COST | [Audit guide](../../research/triples/geometry-audit.md) and [per-interval contracts](FINITE.md) | Prove completeness and disjoint payment of the geometric cases. Certify every imported inequality and label capacity. |
| D6-UPPER | [`OrchardScale.conditional_upper_75`](../../research/triples/orchard_75.lean) | Derive `Input75` for every real violation or bypass a branch with a stronger theorem. The reduction must disappear as an argument of the final theorem. |

## Reading the numerical side backwards

1. [`Input75`](../../research/triples/orchard_75.lean) uses the previous input
   above 79. Below 80 it allows `OrchardSmooth.Entire`, `OrchardQuarter.Near`
   or [`OrchardPath.Input`](../../research/triples/orchard_path_scan.lean).
   The size parameter is the actual number of originals. The possible
   alternatives are deliberately inconsistent with the numerical bounds.
   Construct their hypotheses independently of that inconsistency.
2. The [interval index](../../research/triples/README.md#reading-the-proof)
   gives every transition. [`Input228`](../../research/triples/orchard_228.lean)
   also accepts `OrchardSmooth.Other`. The recursive route is a disjunction.
   Supplying the tail inequalities alone for a branch that has already
   passed to the smooth-set analysis would miss the earlier case split.
3. [`OrchardIncidence.FromMatrix`](../../research/triples/orchard_reduction.lean)
   splits at 269, 281 and 1399. Its late finite branch uses `max n 283`.
   Raising the column bound preserves a matrix. It does not justify
   replacing $n$ in the failure budget. Prove the reference demand
   separately, keeping the correct residue at 282.
4. [`paid`](../../research/triples/orchard_reduction.lean) chooses one common
   denominator and weight certificate from a family. [`certificate`](../../research/triples/orchard_incidence.lean)
   uses strict row sizes greater than nine and a column bound.
   [`sums`](../../research/triples/orchard_reserve.lean) then uses a payment
   at **every** required price on these rows. The quantifier order is
   $\exists F\,\forall p$, with all parameters of the family fixed.
5. [`Rows.ordered_matrix`](../../research/triples/orchard_plane_matrix.lean)
   supplies the matrix from equations and binary selection. The converse
   fails for arbitrary binary data. The [smooth closure](../../research/triples/orchard_smooth.lean)
   needs full smooth selection. Neither statement supplies a payment.
6. [`tail_exclusion`](../../research/triples/orchard_all.lean) has no finite
   endpoint. [The cover proof](../../research/triples/threshold-282.md#the-infinite-tail)
   must bound $B$ and $U$ for the same cover whose path cap bounds
   $n(n-1)$. Deriving that cap by assuming the desired upper bound would be
   circular.

The [older 574 proof](../descent/README.md) and its 492 and 469 extensions,
the nine historical build targets and the 3,306 manuscript are alternative
routes, not premises for the 75 exclusion. The independent small cases can
share definitions and exact arithmetic without presuming the eventual
threshold.
