# Small cases and finite certificates

This is the D7 register. The [manuscript](../derivations.tex) gives the
arguments. The [reproduction guide](../REPRODUCIBILITY.md#archived-verdict-checks-vs-rerun-enumerations)
distinguishes archive inspection, exact recomputation and exhaustive
replay. The baseline is revision `fa3bdf6` with the DIMACS portability
change described below. No entry in this register has an end-to-end
Lean upper bound at this baseline.

| ID | Manuscript claim | Evidence to connect |
| --- | --- | --- |
| S17 | 40 at 17 points | Exclude 42 and 41 in two diagonal charts each. |
| S18 | 46 at 18 points | 48 excluded in Lean. [Three directions](../../Orchard/SmallDirections.lean) at 47. Complete the two sectors. |
| S-ORDINARY | [Preliminary bounds and candidate reductions](DEFECTS.md#the-kellymoser-bound) | Real Lean upper bounds at 17–23 are respectively 42, 47, 53, 59, 66, 73 and 80 after the [matching](../../Orchard/KMGraphBound.lean), [arc](../../Orchard/IsolatedArc.lean) and [moment](../../Orchard/OddHalf.lean) arguments. The remaining top candidates at 17–20 have no high lines. |
| S19-RETAIN | [Sharp retention bound of 55](DEFECTS.md#s-edit-and-s19-retain) at 20 points | Proved for at least 16 retained points of a projective image of the example. The proof permits arbitrary extra points and high lines. |
| S19 | 52 at 19 points | 54 excluded in Lean. The [52-line example](../../Orchard/NineteenResult.lean) is certified. The [isolated points at 53](#three-saturated-sectors-at-19) form an arc. Exclude the remaining cases. |
| S20 | 57 to 58 at 20 points | 60 excluded in Lean. [Three directions](../../Orchard/SmallDirections.lean) at 59. Keep partial exclusions of 58 separate. |
| S21 | 64 to 66 at 21 points | Partial 66 and 65 exclusions, including deletion transfers from 20. |
| S22 | 70 to 73 at 22 points in the public draft | Singleton chart at 73, partial cases at 72 and reductions at 71. |
| S23 | 77 to 80 at 23 points | Four branches at 80, including a deletion to S22. |

The first three equalities and the upper bound in S20 are working
proofs. The last three rows preserve the scope of the earlier manuscript.
They are independent of the conditional threshold at 75. In particular
the 19-point *example alone* suffices to obstruct any continuous threshold
below 20.

## S-CONSTR · Real lower bounds

**Lean update.** [The cyclic theorem](../../Orchard/Lower.lean) supplies
all positive sizes. [The 19-point obstruction](../../Orchard/NineteenResult.lean)
proves `52 ∈ attainable 19` independently of any upper-bound search. The
[projective check](../../Orchard/NineteenChart.lean) uses denominator
$2X+4Y+Z$ with a scale of 84. The earlier exact arithmetic check below
uses another valid chart. See [the proof guide](REAL.md).

* For 17, 18, 20, 21, 22 and 23, specialize the
  [cyclic cubic](../../research/triples/cubic.md) to obtain respectively
  40, 46, 57, 64, 70 and 77. At 20 the default verifier independently
  recounts the first closed coset in
  [singular20_coset.py](../../research/singular20_coset.py).
* For 19, use `bgs_nineteen` in
  [classical_extensions.py](../../research/classical_extensions.py)
  and the manuscript section “Extensions of two classical configurations”.
  Write `f(y) = y^3 - 3y^2 - 18y + 27`. A real root exists between
  −4 and −3 by the opposite endpoint signs. With `x = 6 - y^2/3`,
  the six homogeneous seed vectors, two rotations and centre give 19
  projective points. In the exact field used by the verifier, all
  19 values of `D = X + 2Y + 3Z` are nonzero. The map
  `[X:Y:Z] ↦ (X/D, Y/D)` is a convenient affine chart because the
  coordinate change to `(X,Y,D)` has determinant 3.
* An exact recount gives 15 ordinary lines and 52 triple lines and
  no higher line. The triples are precisely the 46 distinct-index
  zero sums modulo 18 on labels 0 to 17 and the six triples
  `{i, −2i mod 18, 18}` with `i ∈ {1,5,7,11,13,17}`. These account
  for all 171 pairs since `15 + 3 × 52 = 171`.
  The target witness has cardinality 19 and exactly 52 lines against
  `F(19) = 51`. The proof must count lines once and rule out a fourth
  point on each claimed triple.
* A first certificate can verify the 19 denominators, pairwise
  distinction and the 969 unordered determinant tests modulo `f`.
  For each nonzero remainder a polynomial Bézout identity with `f`
  suffices. Prove that the checks imply the real affine cardinality
  and incidence counts, then apply the shared maximum definition.
  No upper bound for 19 enters this construction.

## S-CERT · Common implications

1. Derive the pair budget and local parity in the real plane, including
   the contribution of every high-multiplicity line. Before assuming
   the absence of such lines, account for them in both arguments.
   The ordinary-line estimate used here is Csima–Sawyer as cited in
   the manuscript, applied only in the noncollinear case. It supplies
   at least 8, 9, 9, 10, 10, 11 and 11 ordinary lines at sizes 17–23.
   It still needs proof or a replacement for these sizes. With no
   four collinear, deleting an ordinary-degree-`d` vertex loses exactly
   `(n−1−d)/2` triples. A deleted point on a four-point line can create
   a triple, as happens in S20.
2. Derive the chart from the relevant ordinary graph. Prove that
   projective normalization preserves distinctness and multiplicities,
   including points at infinity. Justify partitions into alternating
   cycles, path or singleton exceptions and all retained matchings.
   A *support* lists the half-lengths of the cycles. For the paired
   charts with width `m`, a canonical row contributes `m!/2` column
   orders before any extra symmetries. Prove coverage under row
   relabeling, coordinate reversals, axis exchange and twin-column
   representatives. Check each use of another chart against a strictly
   earlier certified exclusion.
3. Prove that the real dual lines induce precisely the required
   necessary moves. Within an open sector ordinary crossings reverse
   adjacent inverted pairs and triple crossings reverse adjacent
   descending triples. Simultaneous disjoint blocks may commute.
   Prove parity, inversion and matching tests, treatment of skipped
   wires, synchronization of bundled reversals, and completeness at
   every inversion-free cut. The
   [enumerator](../../research/grid_perfect_ordinary.cpp) uses
   [unbundled](../../research/grid_unbundled_wiring.hpp),
   [bundled](../../research/grid_bundle_wiring.hpp),
   [singleton](../../research/grid_singleton_wiring.hpp) and
   [four-point](../../research/grid_four_line.hpp) recursions.
   A cutoff is an outstanding case until separately discharged.
4. Verify end-to-end that canonical row intervals and order indices
   are exhaustive. Recompute the permutations and all legal successor
   states for each rejected state, or verify a sound certificate of
   infeasibility. Check every retained order by its own argument.
   Matching archive totals is useful for regressions but leaves the
   search semantics open.
5. For the geometric tests, justify strict coordinate orders,
   nonzero denominators, normalization, Pappus and Desargues with
   their nondegeneracy conditions, conic and cubic implications, and
   every determinant identity or ideal-membership certificate. Bind
   each certificate to its precise ordering and crossing list. The
   [order rechecks](../../research/grid_verify_order_rechecks.py)
   and [incidence filters](../../research/grid_incidence_obstructions.py)
   make different claims.

### Signed cases

The [CNF generator](../../research/grid_same_neighbor_sign.py) encodes
a pair cover, ordinary degrees, projected orders, selected projective
implications, diagonal relations and determinant signs.
Prove that every realization in the specified chart gives a satisfying
assignment, including cardinality auxiliaries, fixed axes, omitted wires
and extra Desargues witnesses. Prove an UNSAT checker sound and apply it
to that generated CNF. The necessary implication is from realization to
satisfiability. Both slopes must be covered for an order.

| Ledger | Support | Degree | Orders | DRAT files |
| --- | --- | ---: | ---: | ---: |
| [20/58](../../research/results/grid-20-58-same-neighbor-sign.jsonl) | 2+2+2+2 | 1 | 20 | 40 |
| 20/58 | 2+2+2+2 | 3 | 10 | 20 |
| 20/58 | 2+3+3 | 3 | 4 | 8 |
| [21/65](../../research/results/grid-21-65-sign.jsonl) | 3+3+3 | 2 | 1 | 2 |

All 70 entries match their order, degree, slope, row and column
permutations and CNF digest in the corresponding audits. The last
row concerns order 2908980. These 35 order-degree pairs are the exact
scope of the signed proof files. The [replay script](../../research/grid_verify_same_neighbor_sign.py)
regenerates the clauses, compares both formula and decompressed proof
hashes, and invokes an external DRAT checker. The checker and the
geometry-to-CNF implication remain separate trust obligations.

## S17–S20 · Upper bounds and chart coverage

**S17.** Exclude 42 and then 41. The
[seven-diagonal table](../../research/results/grid-orders-seven-orbits.csv)
has 508 classes, of which 137 and 504 are eligible at the respective
targets. The [six-diagonal table](../../research/results/grid-orbit42-six-orbits.csv)
gives 7,456 and 22,158 eligible classes. The
[coverage merger](../../research/grid_six_exclusion_summary.py) checks
the union of exclusions. Prove the preliminary eligibility tests and
each contributing saturation, order, algebra and wiring exclusion.
At 41 the [degree-eight](../../research/results/grid-17-41-degree-eight-exclusions.csv),
[one degree-six](../../research/results/grid-17-41-one-degree-six-exclusions.csv)
and [two degree-six](../../research/results/grid-17-41-two-degree-six-exclusions.csv)
charts each record 1,103,760 canonical order pairs. The last argument
and a cut test in the manuscript use the external 15-point bound of
31. Supply that dependency or eliminate the uses. For class 12970
the [reflection replay](../../research/grid_six_reflection.py) checks
14 axis-order pairs, three chambers and four finite triple patterns.
Its exact algebra and symmetry do not cover the preceding classes.

**S18.** At [48](../../research/results/grid-even18-perfect-ordinary.csv)
all ordinary degrees are one. At [47](../../research/results/grid-even18-three-extra-ordinary.csv)
an ordinary edge between two leaves still exists by the degree sum.
The two finite sectors have total ordinary excess zero or three
respectively. Each target has seven supports and 65,842,560 order pairs.
The direct excess search permits any compatible distribution, so it
can be verified independently of the degree-seven deletion shortcut
to S17.

**S19.** The following describes the archived route. The [new sector proof](#three-saturated-sectors-at-19) bypasses the collinear case. In the archived argument S18 bounds the ordinary degrees by two at 54 and four at 53.
At [54](../../research/results/grid-19-eight-bundled-pairs.csv), the
ten saturated points require a collinear triple. Justify the
white-secant product normalization and its height-pair contradiction.
The eight-pair direction then leaves nine finite ordinary crossings.
At 53 a degree-four point forces the six-pair chart. In its absence
use eight pairs if three saturated points are collinear, and seven
otherwise. The [full](../../research/results/grid-19-53-full-bundle-degree-two-exclusions.csv)
and [short](../../research/results/grid-19-53-short-bundle-exclusions.csv)
tables record 12, 10 and 8 finite ordinary crossings for 8, 7 and
6 simultaneous pairs respectively. The
[verifier](../../research/grid_verify_nineteen_coverage.py) counts
65,842,560 order pairs at 54 and 197,527,680 across the three branches
at 53. It checks nine archived pilots against their rechecks.
Prove the skipped-wire profiles and the separation condition in the
seven-pair chart before using those rechecks.

**S20.** The [60](../../research/results/grid-even20-perfect-ordinary.csv)
and [59](../../research/results/grid-20-59-ordinary-surplus-exclusions.csv)
ledgers each cover eight paired supports and 4,819,772,160 order pairs.
A leaf edge gives the two-sector chart, with ordinary excess zero or
three. For 59, verify each retained order and its complete crossing
lists. At order 898034777 of support 2+7 the
[integer identity](../../research/results/grid-20-59-2+7-identity.json)
forces `4002314136 (x₃ − x₂) = 0` in one list. The other violates
Pappus. The [live check](../../research/grid_twenty_patterns.py) for
this order covers neither the other orders nor the geometric
normalization. The [coverage verifier](../../research/grid_verify_twenty_coverage.py)
also handles selected 58-line branches.

Keep the following **58-line** reductions independent of the
`t3(20) ≤ 58` goal.

* One four-point line leads to two simultaneous directions with total
  ordinary degree [0](../../research/results/grid-20-58-four-line-d0-exclusions.csv),
  [2](../../research/results/grid-20-58-four-line-d2-exclusions.csv)
  or [4](../../research/results/grid-20-58-four-line-d4-exclusions.csv).
  The argument uses S19 to cap the individual degrees. The three
  tables total 197,527,680 order pairs. These tables lie outside the
  default verifier.
* With an ordinary edge between two leaves, the
  [paired chart](../../research/results/grid-20-58-order-ranges/)
  has complete archived ranges for 3+3+3, 2+2+2+3, 2+2+5 and 2+3+4.
  For 4+5, 3+6, 2+7 and 9 the archived counts are respectively
  1,280/2,304, 1,311/2,552, 1,446/6,528 and 775/10,176 rows.
  Respect the reuse levels in `EXCLUDED_LEAF_SUPPORTS` to prevent a
  circular appeal to an alternative chart.
* Without a four-point line or an edge between leaves, six possible
  ordinary graphs give the [common-neighbor chart](../../research/grid_same_neighbor.py).
  The [row list](../../research/results/grid-20-58-same-neighbor-rows.csv)
  gives 28,074 canonical rows for each of degrees 1 and 3. The
  [archived ranges](../../research/results/grid-20-58-same-neighbor-ranges/)
  cover all 485 rows of 2+2+2+2 in each degree and 112/1,268 rows of
  2+3+3 in degree 3. The signed cases above complete selected
  rechecks within those rows. Preserve the distinct-neighbor chart,
  [drop certificates](../../research/grid_drop_certificates.py) and
  [BGS extension calculations](../../research/classical_extensions.py)
  as independent restrictions on candidates.

## S21–S23 · Partial results

**S21.** S20 implies ordinary degree at most four at 66 and six at
65. Deleting a vertex at the cap leaves a 20/58 paired-leaf instance
with the same finite grid and axis orders. Prove the induced matching,
leaf pair and transfer before importing exclusions. In the
[66-line archives](../../research/results/grid-21-66-order-ranges/)
3+3+3, 2+2+2+3 and 2+2+5 have complete censuses at degrees 2 and 4.
At 2+3+4 all 1,908 rows are covered directly at degree 2. The
degree-4 archive covers only `[583,912)` directly, with the whole
support claimed by deletion. At 4+5 the degree-2 audit covers
144/2,304 rows. The [65-line archives](../../research/results/grid-21-65-order-ranges/)
for 3+3+3 cover 23 and 54 of 148 rows at degrees 2 and 4
respectively. The one signed order at 65 is part of these 23 rows.

**S22.** At 73 there is one three-leaf star and nine isolated edges.
Two star leaves determine the singleton chart with zero ordinary
excess. The [eight-support table](../../research/results/grid-22-73-singleton-rows.csv)
has 262,760 rows. The [public archive](../../research/results/grid-22-73-order-ranges/)
contains 6,300/6,300 rows of 2+2+2+3, 1,400/1,400 of 3+3+3,
6,600/22,680 of 2+2+5 and 3,100/18,900 of 2+3+4. At 72 separate
19 graphs admitting the singleton chart from three requiring the
paired chart. The [singleton audits](../../research/results/grid-22-72-order-ranges/)
cover 1 and 25 rows of 2+2+2+3 at degrees 1 and 3.
The [paired audit](../../research/results/grid-22-72-paired-ranges/)
covers 42 of 513 rows of 2+2+2+2+2. At 71 preserve all three
reductions, allowing one four-point line, a paired-leaf chart without
a four-point line, or the remaining singleton chart.

**S23.** At 80 the isolated-point argument gives a third direction of
degree `d ∈ {2,4,6,8}`. Derive the 12 supports with `10 − d/2`
simultaneous pairs and `13 − d` finite ordinary crossings. Deleting
a degree-eight vertex would give 22/73. A proof of that exclusion
would remove only the degree-eight branch here.

### Additional evidence awaiting archival

Separate working copies report all eight paired-leaf supports at
20/58 and 34,084 of 56,148 common-neighbor rows. The latter includes
both completed 7,592-row branches of 2+6. Further 21/66 degree-2
records report 160 rows each for 3+6, 2+7 and 9. A separate 22/73
reconciliation matched 18,545 intervals covering 262,760 rows
(476,751,744,000 order pairs) and replayed 22 retained orders.
These records extend beyond the tracked files above. Archive their
inputs, code revisions and certificates, recheck the interval joins
and validate the initial exclusions before relying on them. None of
these counts changes the bounds in the opening table.

## Reproduction and acceptance

Use the [pinned Python environment](../../requirements.txt) and
[checker build instructions](../REPRODUCIBILITY.md#verifying-the-70-archived-drat-certificates).
From the repository root the equivalent combined command is

```sh
python -B scripts/verify.py --replay-17-final --replay-18 --drat-trim ../drat-trim/drat-trim --jobs 1
```

This audit ran the default verifier and the optional component checks
separately on Windows with Python 3.12.11, MinGW g++ 13.2.0 and
`drat-trim` revision `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`
(compiled with `-Dgetc_unlocked=getc` on MinGW). All passed, including
both 18-point enumerations, the final 17-point reflected case and all
70 DRAT replays. The 17-, 19- and 20-point upper-bound searches as
a whole were not rerun.

The DIMACS generator and verifier now force LF line endings. A
Windows comparison at 21/65, order 2908980 and slope −1 showed
213,352 CRLF endings with the earlier text writer. With LF the file
hash agrees with the archived digest. Both the CNF hash and
decompressed proof hash remain mandatory.

For each S17–S23 upper-bound entry, acceptance requires a Lean
implication from every real counterexample through the chart and the
certified exclusion of every branch claimed. For S-CONSTR it requires
an actual real point set of the specified cardinality and line count.
Apply the same axiom and clean-build audit to both routes.

## Numbered schedules at 18 and 20

[The finite grid reduction](../../Orchard/WiringCells.lean) sends each
remaining candidate to a single subset of $m\times m$ cells with two
occupied cells per row and per column. The two sweeps have opposite
first-coordinate orders. [The real events](../../Orchard/WiringMoves.lean)
reverse consecutive blocks. [The indexing argument](../../Orchard/WiringOrder.lean)
retains that property when the labels are replaced by ranks.

| Entry | $m$ | Pair moves across both sweeps | Triple moves across both sweeps |
|---|---:|---:|---:|
| `Small.bounded_18` at 47 or more | 8 | 11 | 31 |
| `Small.bounded_20` at 59 or more | 9 | 12 | 41 |

By [separation](DEFECTS.md#separation-at-a-leaf-pair), at most two
pair moves in all can start at odd positions, using one-based indexing.
At 18 all such moves occur in the same sweep. Two of them force a
$4+7$ or $7+4$ split of pair moves. At 20 each sweep has at most one.
Two force a $6+6$ split. [The Lean reduction](../../Orchard/WiringBudget.lean)
supplies necessary conditions. The remaining schedules must still
be ruled out, including any geometric obstruction needed for the
surviving combinatorial cases.

## Three saturated sectors at 19

[The odd bound](../../Orchard/OddHalf.lean) already gives at most 53
triples. At equality there are twelve ordinary lines and no high
lines. An isolated original lies on no ordinary line.
Suppose three isolated originals lie on one line. The
[three directions](../../Orchard/WiringThird.lean) turn the remaining
sixteen originals into a wiring problem with eight double fibres in
each direction. Each of the three sectors requires at least four pair
moves. Since only twelve are available in total, all sectors are sharp.

In a sharp sector, pair moves create two ascents between the paired
positions and triple moves transfer an ascent. These
[necessary local rules](../../Orchard/WiringStrict.lean) map to
[digits of a word](../../Orchard/WiringOrbit.lean), one digit for each
of the sixteen initial ranks. [The orbit checker](../../Orchard/WiringKernel.lean)
verifies the initial state, the required successors and the terminal
indices. [Induction on the actual schedule](../../Orchard/WiringSaturated.lean)
puts each sharp sector in the terminal table. The
[composition proof](../../Orchard/WiringCycle.lean) rules out the required
reversal after three such sectors.

The independent regeneration command
`python -B scripts/wiring_saturated.py` checks both committed tables.
It finds 11,062 states, 942 terminal words and a tree with 664 splits
of depth at most eight. The Lean checker and the geometric reduction
supply the proof. The generation program is outside the trust boundary.

Consequently [`Small.isolated_19_53`](../../Orchard/WiringSharp.lean)
forces an arc of seven to nine isolated originals. The exclusion of
that arc remains a separate problem. This result does not rely on the
archived large enumeration at 53.
