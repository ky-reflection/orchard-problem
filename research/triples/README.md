# The real orchard problem and a conditional threshold of 62

The proposed formula for the maximum number of lines containing
exactly three points of an $n$-point real set is
$$t_3(n)=\lfloor n(n-3)/6\rfloor+1.$$

**For review.** [A separate calculation at 61](seven61/README.md) treats
the seven sizes left in the frontier table. It would extend the conditional
range to 60 under [additional geometric inputs](seven61/README.md#6-what-to-audit-in-the-geometry).
The existing frontier table keeps its original hypotheses. See also the independent
[large-cubic bound](seven61/quarter.md) and [partial results at 57–59](seven61/small.md).

**Status.** The [calculation at 60–71](frontier60.md) covers 60 and 62 through 71
under the stated geometric assumptions. Together with the
[conditional calculation at 72–74](threshold-72.md), this gives a
continuous range beginning at 62. Run `python -B triples/verify_72.py`
and then `python -B triples/verify_frontier60.py` from `research/`.
The [real-plane Lean proof](../../docs/formalization/REVERSE.md)
establishes the exact maximum from 875. This includes the full infinite tail of the
numerical work below.
[The numerical theorem](orchard_75.lean) holds for every
integer $n\ge75$. Turning it into the real-plane result requires the
geometric and combinatorial reduction. The
[review guide](geometry-audit.md) gives the obligations and the limits of
the verification. In particular the claims about the arrangement,
the simultaneous charges and the interpretation of the integer
labels require mathematical review. The [real construction](cubic.md) now has an
[unconditional Lean proof](../../Orchard/Lower.lean). The
[chord and class bounds](middle60.md) cover eighteen middle cases
at 69–71, including [seven at 70](even70.md). The [quadrilateral
test](corner68.md) closes the last seven cases at 68, giving
$t_3(68)=737$ under the same reduction and the new corner lemma.
[Matching complete faces](faces67.md) closes 16 more cases at 66 and 67,
giving conditional maxima of 694 and 715, respectively.
[Pricing deleted ears separately](rays65.md) closes 51 more pairs
at 60–65. The [46-point selection](selection63.md) closes the last
six cases at 63 with conditional maximum 631. The
[high-corner calculation](euler65.md) excludes $(62,27)$.
At 65 the [peak mark comparison](peak65.md) and
[shared chord counts](arc65.md) exclude sizes 45 through 48.
The [two-path and three-class bounds](twopath65.md) close sizes
49 through 52, giving conditional maximum 672.
The [two-rate comparison](joint64.md) covers $(64,42),(64,43)$
and [odd degrees and spare chords](near64.md) cover $(64,49),(64,50)$.
[Occupied third ranks](outer64.md) cover $(64,47),(64,48)$.
[Weighted arc counts](chains64.md) and [nine deletions](deletion64.md)
cover $(64,45),(64,46)$. The [exclusive pairs and exterior
triples](last64.md) close $(64,44)$, giving conditional maximum 651.
The [common central triple](centres62.md) closes eight further
pairs at 61 and 62. The [mark pivot and four-region counts](pivots62.md)
exclude 34–36 at 62. The [three rates](opening60.md) exclude 38–41
at 60. The [individual pair prices](lists60.md) and [three-path
comparison](last60.md) close 42–48, giving conditional maximum 571
at 60. The [nine-point comparison](common61.md) and the
[discount at exterior points](split43.md) extend the exclusions
through 40 at 61 and 43 at 62. The [smooth spare calculation](spares62.md)
excludes 44 at 62 and the [fractional price](slope62.md) excludes 45.
The [pencil bounds](pencils62.md) and [last four populations](finish62.md)
complete the comparison at 62 with conditional maximum 610.
The [41-point class comparison](finish41.md) and the
[42-point calculation](finish42.md) leave [seven pairs](frontier60.csv)
at 61 with conditional upper bound one more than the proposed formula.
The [43-point selection test](window43.md) excludes long paths and
full splits of length at least 43 throughout these seven pairs.

## Formalization and independent lemmas

The [proof map](../../docs/formalization/PROOF_MAP.md) links the
[geometric inputs](../../docs/formalization/GEOMETRY.md) and
[finite certificates](../../docs/formalization/FINITE.md) to their
consumers. Run `python -B triples/verify_auxiliary.py` from
`research/` to check the [single-cover tail](orchard_tail_bridge.lean),
[folded order](orchard_arc_gap.lean) and [additive transform](orchard_transform.lean).
The single-cover argument derives the existing tail input from
price-eight pivot counts, classifications and local payments.
Those counts and payments still need a real geometric derivation.

The [supplementary ear table](four62.csv) has two additional local price columns.
Run `python -B triples/audit_four62.py` from `research/` to check their
inequalities. The table alone makes no claim about the maximum at 62.

## Alternative comparison from 75

[Two local prices](orchard-two-prices.md) gives a conditional argument
using a common weighted incidence bound. It checks sizes 75–113 with
integer and rational arithmetic and treats every size from 114 by
two analytic endpoint comparisons. The [main check](orchard_two_prices.py)
and [independent audit](audit_orchard_two_prices.py) are separate from
the Lean development below.

## Separate regional results

The real Lean proof now supplies [the angular tests](../../docs/formalization/SMOOTH.md#additional-angular-ranges)
and the [actual input to the deep cut](../../Orchard/DeepReal.lean) for each
line-free cubic. The complete inventory and allocation on the common
family at 75 remain open.

The [exterior-pencil estimates](pencil-grid.md) treat a closed grid
and an arbitrary large subset separately. At total size 96, for
example, 64 originals in a closed grid of order at most 82 suffice.
The [large-cubic test](deep_cut_96.md) and
[progression bounds](deep_cut_ap.md) apply to parts of 96–119.
Those numerical ranges are independent of the main certificate.
The arguments at [80–89](fibres-80.md) and [75–79](fibres-75.md)
use the same closed-grid projection with their own character and
defect bounds. The [mean value proof](pencil-mean.md) now supplies
this projection on an arbitrary full real cubic with no line component.
The [real Lean theorem](../../Orchard/PencilProjection.lean) applies
when the minimum smooth population at that size is reached.

## Reading the proof

Begin with [the six-direction count](six.md), then the
[base comparison](threshold-282.md). The shorter intervals modify
specific steps and retain the same formula. The links below lead to
the active argument at each size. Older threshold files and tables
are retained to allow separate checks.

| Actual integer sizes | Derivation | Numerical entry | Every-size checks |
|---|---|---|---|
| 72–74 | [Flex charges and joint counts](threshold-72.md) | [Python](verify_72.py) | [129 slices](descent72_scalar.csv), [18 middle rows](descent72_middle.csv) and [angular extension](deep_cut_72.md) |
| 75–79 | [Real path order, classes and overlap](threshold-75.md) | [75](orchard_75.lean) | [5 rows](every-path-n.csv), [16 middle cases](path_middle.csv) and [41 angular cases](audit_fibre.py) |
| 80–89 | [Boundary curvature and angular fibres](threshold-80.md) | [80](orchard_80.lean) | [10 rows](every-curve-n.csv) and [17 angular cases](audit_fibre.py) |
| 90–119 | [Sector completion and paired ears](threshold-90.md) | [90](orchard_90.lean) | [30 rows](every-close-n.csv) |
| 120–179 | [Triangle components, neighbour expansion and a loss bound](threshold-120.md) | [120](orchard_120.lean) | [60 rows](every-fan-n.csv) |
| 180–191 | [Five columns, shared pivots and shifted triples](threshold-180.md) | [180](orchard_180.lean) | [12 rows](every-five-n.csv) |
| 192–203 | [Signed coverage and adjacent mixed triples](threshold-192.md) | [192](orchard_192.lean) | [12 rows](every-blend-n.csv) |
| 204–206 | [Contacts, empty gaps and integer incidences](threshold-204.md) | [204](orchard_204.lean) | [3 rows](every-tile-n.csv) |
| 207–209 | [Ordinary transfers and a support estimate](threshold-207.md) | [207](orchard_207.lean) | [3 rows](every-slice-n.csv) |
| 210–212 | [The far edge and a class allowance](threshold-210.md) | [210](orchard_210.lean) | [first 3 rows](every-scale-n.csv) |
| 213–215 | [A forced double across a quadrilateral](threshold-213.md) | [213](orchard_213.lean) | [rows 4–6](every-scale-n.csv) |
| 216–218 | [Opposite sectors and one shared payment](threshold-216.md) | [216](orchard_216.lean) | [rows 7–9](every-scale-n.csv) |
| 219–221 | [An ordinary triangle forces a double flag](threshold-219.md) | [219](orchard_219.lean) | [rows 10–12](every-scale-n.csv) |
| 222–224 | [A second short path and distinct pivots](threshold-222.md) | [222](orchard_222.lean) | [rows 13–15](every-scale-n.csv) |
| 225–227 | [The rank of a pivot and a folded pencil](threshold-225.md) | [225](orchard_225.lean) | [rows 16–18](every-scale-n.csv) |
| 228–230 | [A two-sided singleton credit](threshold-228.md) | [228](orchard_228.lean) | [rows 19–21](every-scale-n.csv) |
| 231–233 | [Exposed blocks and a shared missing apex](threshold-231.md) | [231](orchard_231.lean) | [rows 22–24](every-scale-n.csv) |
| 234–236 | [Two edges after a rejected proposal](threshold-234.md) | [234](orchard_234.lean) | [rows 25–27](every-scale-n.csv) |
| 237–239 | [A regular face and two diagonal allowances](threshold-237.md) | [237](orchard_237.lean) | [rows 28–30](every-scale-n.csv) |
| 240–242 | [The middle flag and two short runs](threshold-240.md) | [240](orchard_240.lean) | [rows 31–33](every-scale-n.csv) |
| 243–245 | [A separate bound on large classes](threshold-243.md) | [243](orchard_243.lean) | [rows 34–36](every-scale-n.csv) |
| 246–248 | [Paired exterior requests](threshold-246.md) | [246](orchard_246.lean) | [rows 37–39](every-scale-n.csv) |
| 249–251 | [Two missing rays and additive energy](threshold-249.md) | [249](orchard_249.lean) | [rows 40–42](every-scale-n.csv) |
| 252–254 | [Unused singleton ends and intermediate overlap](threshold-252.md) | [252](orchard_252.lean) | [rows 43–45](every-scale-n.csv) |
| 255–257 | [One missing ray](threshold-255.md) | [255](orchard_255.lean) | [rows 46–48](every-scale-n.csv) |
| 258–260 | [Scaled nine-unit cover](threshold-258.md) | [258](orchard_258.lean) | [last 3 rows](every-scale-n.csv) |
| 261–263 | [Ordinary centers and a projective obstruction](threshold-261.md) | [261](orchard_261.lean) | [first 3 rows](every-credit-n.csv) |
| 264–266 | [Complementary cuts](credit.md) and [restored cosets](augmented.md) | [264](orchard_264.lean) | [last 3 rows](every-credit-n.csv) |
| 267–269 | [Near-complete grids and mixed triples](threshold-267.md) | [267](orchard_267.lean) | [3 rows](every-mesh-n.csv) |
| 270–281 | [Joined paths](threshold-270.md) | [270](orchard_270.lean) | [12 rows](every-chain-n.csv) |
| 282–1399 | [Six directions and the incidence comparison](threshold-282.md) | [base](orchard_all.lean) | [1,118 rows](every-n.csv) |
| 1400 onward | [The infinite tail](threshold-282.md#the-infinite-tail) | [universal integer proof](orchard_all.lean) | No truncation |

The [matrix reduction](orchard_reduction.lean) is used from 267
onwards, with the same finite-family argument also used in the
earlier groups of sizes. The main entry is
`OrchardScale.exclude_from_75`. The theorems
`conditional_upper_75` and `conditional_maximum_75`
make the assumptions of the Std route explicit. The [Mathlib entry](../../Orchard.lean)
provides the real witness separately. A successful build of these
files alone does not establish that real configurations provide the
input. The [smooth alternatives](orchard_branches.lean) connect the
all-smooth, small-complement and earlier large-curve counts to this
entry. Proofs of auxiliary inequalities can still be checked
separately without being used to construct the input inside Lean.

The [signed defect graph](defect.md) and the [affine cubic lemmas](plane.md)
have independent Lean targets. The threshold uses the defect counts and
a geometric incidence comparison. It does not assume a lower bound on the
number of signed crossings, or invoke the affine results automatically.

## Direct exclusions on a single integral cubic

For $m$ smooth originals on the cubic and $k=n-m\ge1$ other points,
the [quarter proof](quarter.md) excludes a violation at $m\ge70$,
$m\ge4k+14$. A different [reflection and projection proof](spectrum.md)
works at $239k+10200\le70m$ and also supplies a stronger local test
using defect degrees. These arguments have no cutoff on $n$.
The regional Lean proofs do not require any of the interval tables.
They check the finite-set arguments and the stated numerical
implications. The finite Fourier estimate and real-plane inputs
are explained in the notes.

## Reproduce

Run `python -B triples/verify_75.py` for 75–79. It checks all 350
size pairs, the rank sums and the two class-price calculations.
Use `--skip-flows` to reuse the label allocations checked at 120.
Run `python -B triples/verify_80.py` for 80–89. It checks both
local price tables, the angular cases and all 5,576 comparisons
between the two cost algorithms. Add `--skip-flows` to reuse the
label table checked at 120.
Run `python -B triples/verify_90.py` for 90–119. Its
[independent check](audit_close.py) uses the local prices and the
same label allocations as 120. Use `--skip-flows` to reuse the table.
Run `python -B triples/verify_120.py` to check just 120–179. It checks
both label allocations, the signed local costs, the loss table and
independent partitions. Add `--skip-flows` to use saved label prices.
The [audit of the 120 rows](audit_120.py) uses standard Python only.
Run `python -B triples/verify_180.py` to check 180–191 with the saved
mesh vertices and both new allocation passes. Add `--skip-flows` to
use the saved fees. Use `python -B triples/verify_192.py` for 192–203.
For earlier three-size additions use
`python -B triples/verify_204.py`, `python -B triples/verify_207.py` or
`python -B triples/verify_210.py` for its three sizes. The first two
accept `--skip-flows` when their new allocations have already been checked.
Use `python -B triples/verify_regions.py`, `python -B triples/verify_plane.py`
and `python -B triples/verify_defect.py` for the separate structural results.

Run in the parent directory of this folder. The published copy uses
`research/` as that directory. The numerical proof uses Lean 4.36.0
with its standard library. The Python checks were tested on Python
3.13.1 with [these two packages](requirements.txt). They do not need
the historical small-case environment.

```sh
python -m pip install -r triples/requirements.txt
python -B -u triples/verify.py --part quick
bash triples/verify_lean.sh
```

The quick pass validates local identities, component comparisons,
profile usage, band coverage, individual sizes and the CSV to Lean
table conversions. It reads the profile tables. To reconstruct those
tables, test the [ranked models](ranked.md) and check the allocations
in the opposite direction, run

```sh
python -B -u triples/verify.py --part allocations
python -B -u triples/verify.py --part reverse
```

Omit the Python option to run all three parts. Add
`--history` to `verify_lean.sh` to compile the nine additional
overlapping routes beginning at 282, 294, 318, 324, 330, 384, 469,
492 and 574. Each invocation creates an empty temporary directory
for Lean modules. The script rejects proof placeholders and native
evaluation in the reported axiom lists. No precompiled module is
needed. Windows users with Lean in WSL can run the same sequence with
`pwsh -NoProfile -File triples/verify.ps1 -History`.

With a native Windows installation use
`pwsh -NoProfile -File triples/verify.ps1 -Part lean -History -LeanExe lean.exe`
or pass the full executable path. [The native runner](verify_lean.py)
reads the same module list and builds serially in a fresh directory.
Omit `-Part lean` to run all Python checks first.

Combining thirteen CSV reports with the middle and angular cases
gives 1,325 consecutive integers, 905,665 size cases and 2,879,863
positive quadratic checks. At 75–79 the 293 incidence cases use
1,105 distinct comparisons with 19,026 occurrences. The 16 middle
and 41 angular cases use separate integer checks. At 80–89 there are 697 incidence cases with
982 distinct comparisons and 39,966 occurrences. The 17 remaining
size pairs use the angular proof, with no quadratic comparisons.
For 90–119 there are 691 distinct positive comparisons and 151,082
occurrences counting each applicable size pair.
For 120–179 this includes 7,565 comparisons counted again at each
applicable size pair, giving 2,445,018 occurrences.
A size case can cover many actual configurations. The totals count
arithmetical cases only. For each positive comparison the independent
checker proves positivity on the whole real interval for the incidence
parameter. It maximises a rational quotient at 75–179, checks the
exact quadratic minimum at 180–203 and 282–1399,
and uses rational subdivision at 204–281. The infinite tail is a quantified inequality in Lean.

The proposal scripts are optional. They may use floating point to
choose rational certificate rows. The verifying scripts use integer
or exact rational checks on those rows. In the allocation stage SciPy
proposes flows. Each checked allocation is verified by integer
capacity, conservation and residual tests. The three regenerated
profile files must match the published bytes. Checks use cardinalities
and local labels throughout. There is no search over real point sets,
matroids or line orders.
