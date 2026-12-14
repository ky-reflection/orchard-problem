# Finite exclusions and their inputs

[Roadmap](ROADMAP.md) · [Geometry](GEOMETRY.md) · [Derivations by size](../../research/triples/README.md) · [Local obligations](../../research/triples/geometry-audit.md)

The entry [`OrchardScale.exclude_from_75`](../../research/triples/orchard_75.lean)
proves `∀ n : Int, 75 ≤ n → ¬ OrchardScale.Input75 n`. Each disjunct below
is an **excluded numerical witness**. A proof for real points must send
every violation to one of them. For example, kernel evaluation of a list of
valid price comparisons gives no evidence that a real component earns those
prices. The lower construction is independent.

## F-COVER · Interval ledger

The 13 reports concatenate to 1,325 consecutive actual integers. A separate
read of the CSVs checked increasing consecutive values, positive minimum
demand, positive recorded slacks where present, and the totals below.
The unit called a case depends on the report. Some count a collapsed range
of values of the largest size once, some include an auxiliary index, and
some count every size including the large-curve alternatives. Quadratics
count occurrences at the granularity used by the corresponding checker.

| Actual $n$ | Report | Recorded cases | Quadratics | Least demand in report units |
|---|---|---:|---:|---:|
| 75–79 | [Path](../../research/triples/every-path-n.csv) | 293 | 19,026 | 1527/16 |
| 80–89 | [Curve](../../research/triples/every-curve-n.csv) | 697 | 39,966 | 1079/16 |
| 90–119 | [Close](../../research/triples/every-close-n.csv) | 2,604 | 151,082 | 571/8 |
| 120–179 | [Fan](../../research/triples/every-fan-n.csv) | 7,368 | 2,445,018 | 261/4 |
| 180–191 | [Five](../../research/triples/every-five-n.csv) | 2,238 | 40,743 | 49 |
| 192–203 | [Blend](../../research/triples/every-blend-n.csv) | 2,382 | 10,242 | 205 |
| 204–206 | [Tile](../../research/triples/every-tile-n.csv) | 20,196 | 2,307 | 22563/100 |
| 207–209 | [Slice](../../research/triples/every-slice-n.csv) | 21,348 | 1,179 | 7221/10 |
| 210–260 | [Scale](../../research/triples/every-scale-n.csv) | 509,595 | 52,521 | 177/25 |
| 261–266 | [Credit](../../research/triples/every-credit-n.csv) | 55,068 | 13,257 | 21/10 |
| 267–269 | [Mesh](../../research/triples/every-mesh-n.csv) | 27,534 | 10,347 | 8 |
| 270–281 | [Chain](../../research/triples/every-chain-n.csv) | 110,136 | 27,126 | 33/100 |
| 282–1399 | [Base](../../research/triples/every-n.csv) | 146,132 | 67,049 | 429/40 |
| Total | | 905,591 | 2,879,863 | |

[`verify.stitch`](../../research/triples/verify.py) also adds 16 middle and 41
angular cases at 75–79 and 17 angular cases at 80–89. This gives 905,665
cases overall. These extras have no scalar quadratics. At $n=282$ the report
row with reference size 283 is intentional. At 1400 the argument switches
to a universally quantified inequality.

## F-BOUNDARY · What is already in Lean

* The [matrix reduction](../../research/triples/orchard_reduction.lean)
  constructs **one** incidence certificate before varying the price.
  [`Bill`](../../research/triples/orchard_reserve.lean) asks for a permissible
  removal, a sublist of remaining rows, admissible profiles with matching
  sizes and positive pay, and sufficient total pay. Prove this for every
  eligible row on that family. A different list of paid rows at different
  prices is permitted. Changing the underlying family invalidates the common
  scalar argument. A common family alone does not imply the payment bound.
* [`OrchardRange.no_sums_for`](../../research/triples/orchard_scalar.lean)
  takes the scaled inequality through the quadratic minimum and summation.
  For the base bands, $T/c=1000t$, $c>0$, the stored price is $100p$, and
  `need` and `pay` use a factor of 250,000. Removing the largest curve at
  lower endpoint $u$ requires $9N<u^2$ and the denominator $u-9$.
  At 75–179, [`OrchardFan.band`](../../research/triples/orchard_fan_scan.lean)
  evaluates the comparison at the last size of a block. Its auxiliary
  negative slope is an encoding of constant demand there. Physical prices
  are $P=4p$, money is in sixteenths, and `L` counts **six** orders of
  internal triples. Keep these units separate.
* The integer exclusions and their finite scans use ordinary Lean proofs
  and `decide +kernel` in the active Std modules. The 20 uses of
  `native_decide` in [the early threshold](../../research/orchard_threshold.lean)
  belong to a separate historical route. The [baseline runner](../../research/triples/verify_lean.py)
  rejects `sorryAx` and `Lean.ofReduce` in printed output. Check the actual
  names in each `#print axioms` as well. Filtering a log by itself cannot
  certify that the printed declarations cover the desired result. The
  [historical 282 file](../../research/triples/orchard_282.lean) has a
  different input from [the active base](../../research/triples/orchard_all.lean).

## Required witnesses by branch

The identifiers below refer to open obligations on the real reduction and
its finite certificates. The linked exclusions prove contradictions from the
corresponding inputs. For each row, an acceptable bridge proves that a
violation with the indicated parameters supplies those inputs or a previously
excluded alternative. It must also prove that the parameters exhaust the
real possibilities.

| ID and sizes | Entry after the smaller ranges | Evidence and missing witnesses |
|---|---|---|
| F-TAIL, 1400 onward | [`OrchardRange.tail_exclusion`](../../research/triples/orchard_all.lean) | [`OrchardTail.Cover.tail`](../../research/triples/orchard_tail_bridge.lean) supplies the line cap and the two required inequalities $8B+U\le87n-630$ and $n(n-1)\le\max(128,2L)B+U$ from a cover for $n\ge809$. Build the pivot lists, exceptional counts and payments of [one actual cover](GEOMETRY.md#g-tail--the-range-from-1400). The contradiction uses $n\ge1400$. |
| F-282, 282–1399 | [`OrchardIncidence.late`](../../research/triples/orchard_reduction.lean), [`finite_exclusion`](../../research/triples/orchard_all.lean) | Use $N=\max(n,283)$ and the [seven frames](../../research/triples/orchard_coverage.lean). At 282 pay for the increase in demand using the divisibility bonus of [the base proof](../../research/triples/threshold-282.md). Certify the component caps, [six-direction hulls](../../research/triples/curves282.csv) and reserves in all [76 bands](../../research/triples/bands_all.csv), including zero excess. |
| F-270, 270–281 | [`OrchardIncidence.middle`](../../research/triples/orchard_reduction.lean) | Give $0\le A\le160$, $33\le x\le160$ and joined-path bills with [buckets](../../research/triples/orchard_chain_boxes.lean) $(271,272),(274,275),(277,281)$. Verify the shift to the larger of $n$ and the first bucket endpoint, [hulls](../../research/triples/curves_chains.csv) and [bands](../../research/triples/bands_chains.csv). |
| F-267, 267–269 | [`OrchardIncidence.early`](../../research/triples/orchard_reduction.lean) | Same ranges of $A,x$. At $A\ge154,x\le42$ supply [`DirectInput`](../../research/triples/orchard_mixed.lean) for the mixed counts. Else certify [adjusted hulls](../../research/triples/curves_mesh.csv) and [mesh bills](../../research/triples/bands_mesh.csv) at $\max(n,268)$. |
| F-261, 261–266 | [`OrchardCredit.First`](../../research/triples/orchard_264.lean) | The same direct corner uses [`OrchardCredit.Direct`](../../research/triples/orchard_credit.lean). Prove complementary cuts and the ordinary-center credit for the [net rows](../../research/triples/bands_credit.csv) with references 262 or 265. |
| F-210, 210–260 | [`OrchardScale.First`](../../research/triples/orchard_258.lean) | The 17 three-size blocks share [`refN`, `pivot` and `key`](../../research/triples/orchard_scale_core.lean). Above `largest n` supply [`Payment`](../../research/triples/orchard_scale_cost.lean) through 156 at 210–212 and through 160 thereafter. Below that split use the direct cases below or the [scaled bills](../../research/triples/bands_scale.csv). |
| F-207, 207–209 | [`OrchardSlice.First`](../../research/triples/orchard_207.lean), [`OrchardSharp.Large`](../../research/triples/orchard_sharp.lean) | Through 130 use [`OrchardTrade.Direct`](../../research/triples/orchard_trade.lean) at $A\ge120,x\le42$, otherwise [bills](../../research/triples/bands_slice.csv) at $\max(n,208)$. From 131 prove the cover and the conditional translation or energy comparison starting at 155. |
| F-204, 204–206 | [`OrchardTile.First`](../../research/triples/orchard_204.lean), [`OrchardTurn.Large`](../../research/triples/orchard_contact_turn.lean) | Through 127, $A\ge109,x\le42$ uses `OrchardCompare.First` up to 119 and [`Joint`](../../research/triples/orchard_contact_joint.lean) from 120. Prove one contact model for both systems. For [the other bills](../../research/triples/bands_tile.csv) at $\max(n,205)$, $A<76$ also needs [`OrchardOccupancy.Small`](../../research/triples/orchard_occupancy.lean) on the same family. From 128 give the large cover and from 153 its translation comparison. |
| F-192, 192–203 | [`OrchardBlend.First`](../../research/triples/orchard_192.lean), [`OrchardHundred.Large`](../../research/triples/orchard_hundred_gap.lean) | Through 124 supply [`Primal`](../../research/triples/orchard_blend_bill.lean) for all accepted slices. Derive the signed demand, mixed counts, primary and secondary bounds from common assignments. From 125 use the cover and the translation test when $m\ge148$ and $n-m\le45$. |
| F-180, 180–191 | [`OrchardFive.First`](../../research/triples/orchard_five_exclude.lean), [`OrchardBridge.Large`](../../research/triples/orchard_bridge_gap.lean) | Through 114 provide [`Primal`](../../research/triples/orchard_five_bill.lean) with the doubled demand and padded [label fees](../../research/triples/five_fees.csv). From 115 below the quarter cutoff derive `Ledger`, `Caps` and the gap or retained coset. The support bounds use the [chain data](../../research/triples/bridge_180.csv). |
| F-120, 120–179 | [`OrchardFan.Input`](../../research/triples/orchard_fan_bill.lean) | For $0\le m<4(n-m)+14$ provide the common inventory, [component prices](../../research/triples/fan_local.csv) and [quotes](../../research/triples/fan_120.csv). Primary [translation savings](../../research/triples/deep_cut_base.csv) apply at 120–150 with $3(n-m)\le m$. |
| F-90, 90–119 | [`OrchardClose.Input`](../../research/triples/orchard_close_bill.lean) | Through $\lfloor(4n+13)/5\rfloor$ provide sector completion, paired ears and the full bad-corner budget for [these rows](../../research/triples/close_rows.csv). [`circle_bound`](../../research/triples/orchard_close_scan.lean) needs $k\ge9$ and actual tangent and flex counts on a closed grid. |
| F-80, 80–89 | [`OrchardCurve.Input`](../../research/triples/orchard_curve_bill.lean), [`OrchardFibre.Input`](../../research/triples/orchard_fibre.lean) | Through `last n` use [four slice prices](../../research/triples/curve_rows.csv) and the common inventory below. Up to `top n` the remaining angular counts at $n=80,81,82,83,85$ are $7,3,4,2,1$. |
| F-75, 75–79 | [`OrchardPath.Input`](../../research/triples/orchard_path_scan.lean) | Provide `Small`, `Case.Source` or `Frame.Pattern` in the indicated subrange below. The [middle table](../../research/triples/path_middle.csv) uses 13 positive translation losses and 10 class-size tests among 16 rows. |

The F-210 direct corner requires $A\ge\mathrm{pivot}(n)$ and
$x\le\mathrm{xend}(n)$, with endpoint 42 through 251 and 40 afterwards.
Use [`OrchardJoint.Direct`](../../research/triples/orchard_joint.lean) through
224, [`OrchardRanked.Direct`](../../research/triples/orchard_ranked.lean)
through 227, [`OrchardScale.Isolated`](../../research/triples/orchard_isolated.lean)
through 245, then [`OrchardScale.Direct`](../../research/triples/orchard_scale_cost.lean).
The changing local prices and their geometric conditions are indexed in
the [transition audit](../../research/triples/geometry-audit.md).

### F-SMOOTH · Alternatives shared by the intervals

* At 75–191 [`OrchardSmooth.Entire`](../../research/triples/orchard_branches.lean)
  treats the all-smooth set by its loss gap or a deleted coset.
  [`OrchardQuarter.Near`](../../research/triples/orchard_180.lean) needs
  $k\ge1$, $m\ge70$ and $m\ge4k+14$ together with the actual gap,
  outlier, energy, insertion and restoration bounds as appropriate.
  [`OrchardQuarter.exclude`](../../research/triples/orchard_quarter.lean)
  proves the numeric contradiction. The remaining sizes through 89 extend to
  $\max(69,\lfloor(4n+13)/5\rfloor)$.
* At 192 and above the [entry via `Input228`](../../research/triples/orchard_228.lean)
  and the preceding wrappers also permit [`OrchardSmooth.Other`](../../research/triples/orchard_branches.lean).
  This comprises `Entire`, [`Small`](../../research/triples/orchard_uniform.lean)
  with `Uniform`, `Density` at 240–251, `Augmented` at 252–266, and `Near`
  from 267. The latter needs $k\le n-161$ through 281 and $k\le102$
  thereafter. The range of a conditional exclusion alone cannot prove a
  real violation has so small a complement. At 210–227 use
  [`OrchardPeak.Large`](../../research/triples/orchard_peak.lean) from 157
  through the first three sizes and from 161 subsequently. At 228–239
  use [`OrchardDiagonal.Large`](../../research/triples/orchard_diagonal.lean)
  from 161. These large alternatives apply outside the uniform branch.
* Keep the [spectral region](../../research/triples/orchard_spectrum.lean)
  separate. `OrchardSpectrum.linear` handles $239k+10200\le70m$ with
  $k\ge1$ by a numerical split. `exclude` and `local_exclude` still need
  `Spectral`, the restoration and insertion inequalities. Similarly the
  [pencil comparison](../../research/triples/orchard_pencil_bound.lean)
  needs the actual spacing and graph data, and the
  [rounded version](../../research/triples/orchard_pencil_grid.lean) needs
  `Marked` at each exterior point and the cut count. For example `grid96`
  proves the numerical predicate `Rounded 64 32 82 4 15`. It does not
  construct the grid or its marks.

## F-75 · Primary, secondary and angular checks

| $n$ | `Small` | `Case.Source` | `Frame.Pattern` |
|---|---|---|---|
| 75 | 0–57 | 58–60 | 61–69 |
| 76 | 0–54 | 55–59 | 60–69 |
| 77 | 0–57 | 58–61 | 62–69 |
| 78 | 0–60 | 61 | 62–69 |
| 79 | 0–60 | 61–63 | 64–69 |

**F-STOCK.** Choose the family, maximum smooth size $m$, stocks and internal
triple counts before pricing. Use zero for the empty maximum. At 75–179 the
draft takes all integral cubics with at least twelve smooth originals. For
75–89 the [inventory](../../research/triples/orchard_curve_bill.lean)
requires `Local` at *all six* [offered prices](../../research/triples/orchard_curve_data.lean)
$48,51,54,58,64,72$, although the [75 rows](../../research/triples/path_rows.csv)
use only the first five. At 90–179 `counts` quantifies over every integer
$44\le P\le96$. The [piece and class partitions](../../research/triples/orchard_fan_pack.lean)
may differ but must have equal total vertex counts in expanded batches.
Supply their `Legal` proofs, the per-price fee and label potentials, the
correct [`Limit`](../../research/triples/orchard_curve_pack.lean) for the
applicable fee law, and all `Quotes`. The common stock requirement is stronger
than recomputing an optimal stock at each price.

**F-CUT.** The [loss input](../../research/triples/orchard_deep_cut.lean)
requires $W\ge0$ divisible by three and a *single* pair $g,d$ supplying
`Witness` for **every** admissible $M,H$. Construct these from actual cut
counts, including the closures and Melchior bound in `Restored`.
[`Case.Source`](../../research/triples/orchard_path_scan.lean) requires
a matrix with exactly $n$ columns, the primary row first and only the
positive secondaries retained. Justify dropping nonpositive terms in
`Local`. Supply the per-secondary charges, including the linear upper
bound at sizes through $n-m+5$. [`OrchardOverlap.Tariff.bound`](../../research/triples/orchard_overlap.lean)
then bounds the whole list. The minimum gap between demand and both bills
is $(19191-18336-672)/16=183/16$ at $(75,58)$.

**F-ARC.** At 75–89 give [`Frame.Pattern`](../../research/triples/orchard_fibre.lean)
once [`Ready`](../../research/triples/orchard_fibre_bound.lean) is known.
The latter contains a conditional spectrum estimate for `Marked` data.
The [real projection](../../Orchard/PencilProjection.lean) now supplies
the required estimate from [the pencil proof](../../research/triples/pencil-mean.md).
It gives a uniform allowance of 87, also sufficient where the numerical
argument permits 90. The [angular proof](SMOOTH.md#short-arcs-at-7589)
includes the exceptional size pair $(76,60)$. Its population requirement
leaves the other real branches at these sizes open.

### F-BOOK · A shorter certificate for the ten nonzero-length rows

The [independent replay](../../research/triples/audit_primary_short.py)
reduces the two partition calculations for the **primary** in these ten
rows. It assumes the [class caps](../../research/triples/path-bounds.md),
the [label bounds](../../research/triples/fan-labels.md) and the stated
cut. In each row a full pair is impossible, either by odd $m$ or by
$(m/2-k)(k-1)>f$ where $k=n-m$ and $f=n-4-2[3\mid n]$. Applying this
test geometrically still requires the full-pair argument.

Use a single label price $q=23$ for $m=57$ and $q=28$ otherwise.
Let $E$ be the largest allowance in [the table](../../research/triples/fan_labels_costs0.csv)
over rank, repeat, split and separate at size $m$ and circle at
$\min(m,\lfloor(n+3)/2\rfloor)$. The selected $(q,E)$ for $m=57,\dots,63$
are $(23,285),(28,6),(28,42),(28,78),(28,116),(28,156),(28,198)$.
For $8\le v\le A$ set

$$
r_v=\max\left(\left\lceil\sqrt{12v-3}\right\rceil,
              \left\lceil\frac{6v-E}{q}\right\rceil\right),\quad
c_v=2r_v-11,\quad w_v=v+r_v+3,\quad p_v=v-c_v.
$$

Here $r_v$ lower-bounds both the chain count of a piece and the label
count of a class. At $P=48$ a piece with $j$ chains pays
$192(j-9)+672=96(2j-11)$. Put $c_0=0$ and $c_s=A$ for $1\le s<8$.
In all ten rows the finite test gives $c_{s+v}\le c_s+c_v$ for every
$0\le s\le A-v$. Thus $96c$ supplies the one-step `Potential` for
pieces with $j\ge r_v$ and ceiling $A$. A class of size $v$ earns at most
$96p_v$ and uses at least $w_v$ triples. For any actual list its total
minimum weight is bounded by

$$
R=\left\lfloor\frac{\min(m(m-3)+6,n(n-1)+f-3mk-w)}{6}\right\rfloor ,
$$

where $w$ is the row's cut loss. Class sizes are at most $A$ and every
pair has sum at most $S$, including pairs of equal size from different
classes.

The following test proves that a residual list with maximum allowed size
$b$ and budget $R$ has profit at most $T$ in units of 96. Discard items
with nonpositive profit. Reject negative budgets or targets. If every
eligible $v\le b$ with $w_v\le R$ and $p_v>0$ satisfies
$R p_v<(T+1)w_v$, summing proves the claim by integrality, with the
empty list immediate. Otherwise, in a nonempty list select a largest
class $v$ and check every possible such choice with parameters

$$
  \left(\min(v,\max(0,S-v)),\ R-w_v,\ T-p_v\right).
$$

This includes all repetitions. At most two removals suffice from
$(A,R,\mathrm{primary}/96)$, with 157 nodes requiring a split across
the ten rows. The short lists in `TIGHT` reach the exact caps in this
relaxation. They make no assertion about geometric realizability.

For the [`Book.Correct` interface](../../research/triples/orchard_path_pack.lean)
take `best` to be 96 times the maximum over the same finite lists at each
budget and ceiling. The empty list is allowed and each item has positive
weight, so length is bounded. Prepending an arbitrary allowed first
class of size $v$ leaves the ceiling $\min(b,\max(0,S-v))$. A nonempty
tail has sizes at least eight, so clipping a negative bound at zero
allows no extra class. The optional replay tests this **unordered**
one-step inequality and budget monotonicity over 1,372,019 states and
135,227,371 steps. Additional actual labels increase the weight and hence
only decrease the residual budget. The compact proof can avoid exporting
that full table to Lean.

Run from the repository root.

```sh
python -B research/triples/audit_primary_short.py
python -B research/triples/audit_primary_short.py --full-book
```

The second command uses NumPy for integer comparisons. The default pass
uses only the standard library. Both read existing data without regenerating
it. The six other middle rows still need the ordinary component estimate.
To close F-BOOK in Lean prove the two-removal check sound by induction
on its depth, derive the one-step potential, and specialize the ten cases
by kernel reduction. Then establish the class hypotheses from the
[segment pattern](../../research/triples/orchard_segment.lean), actual ranks
and disjoint expansions. The replay alone supplies none of these bridges.

## F-FLOW · Acceptance of the external computations

Run the [full verification groups](../../research/triples/verify.py) from
`research/` using `python -B triples/verify.py --part quick`, then
`--part allocations` and `--part reverse`. The quick pass reads saved
profiles. The other passes rebuild the three hull files, check the
ranked and contact models, and replay allocations in both directions.
Use [`verify_75.py`](../../research/triples/verify_75.py) for the focused
replay and [the reproducibility guide](../REPRODUCIBILITY.md) for the
independent targets. These calculations remain external to the kernel.

1. Prove the candidate integer labels cover all real pieces and classes.
   For a model with row supply $s$, check nonnegative assignments to
   incident labels, row sums at most $s$, label loads at most $q$ and
   total unassigned supply at most $E$. Restricting to selected rows
   then proves $s\,\#\text{rows}\le q\,\#\text{labels}+E$ when all
   their labels are counted. A feasible assignment suffices. Apply the
   correct scale, including $s=6$ for [fan labels](../../research/triples/fan_labels_costs.py)
   and $s=3000$ for [the base profiles](../../research/triples/check_six.py).
   Prove completeness of the model parameters and symmetries before
   reusing one assignment at several values.
2. Turn the resulting capacities into legal partition rules and prove
   all one-step and final inequalities. Deal separately with full pairs
   and circles, minimum part sizes, the one-time expansion allowance,
   and the pure and cut budgets. At 204–281 include the repeated-user
   adjustment and the exact reserve checks in [the box replay](../../research/triples/audit_chain_range.py).
   Keep the two systems of cuts distinct and justify every rounded mean.
3. Check the relation of these quantities to the **actual** Lean data.
   For example [`path_cover.py`](../../research/triples/path_cover.py)
   reconstructs [`orchard_path_data.lean`](../../research/triples/orchard_path_data.lean).
   Equality of generated files is a useful regression check. The kernel
   proof must instantiate the semantic inequalities with these same
   rows, including the signs, all size caps and closed endpoints.

## Actual inputs from one smooth set

For a fixed full cubic with no line component let $W$ be its smooth
originals. [The real deep cut](../../Orchard/DeepReal.lean) constructs
`OrchardDeepCut.Input` in a violation with $m=|W|$, $k=n-m$ and
`deepLoss S W`. [The exact identity](../../Orchard/DeepTables.lean)
is $6|\operatorname{inner}(S,W)|=\operatorname{cutBase}(n,m)-\operatorname{deepLoss}(S,W)$.
The inner lines are exact triples of $S$ wholly in $W$.

The entries `cubic_curve_allowed`, `cubic_close_allowed` and
`cubic_fan_allowed` bound **the same sixfold count** by the corresponding
three table functions. The pure upper bound and both versions of the
cut are checked from the real curve. This proves one component of the
inventory. Selecting the family, paying for overlaps and meeting all
the local allocation constraints remain distinct obligations.
The [additional angular ranges](SMOOTH.md#additional-angular-ranges)
use independent finite rows with real input.
