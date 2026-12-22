# Formalization status

[Roadmap](ROADMAP.md) · [Dependencies](PROOF_MAP.md) · [Open obligations](OBLIGATIONS.md) · [Audit commands](AUDIT.md)

## Claims and their boundaries

| Claim | Current evidence | Missing implication |
|---|---|---|
| Conditional continuous threshold **75** | [Merged PR 19](https://github.com/ky-reflection/orchard-problem/pull/19), [`OrchardScale.exclude_from_75`](../../research/triples/orchard_75.lean) | Produce the input from an arbitrary violating real configuration. |
| Continuous real maximum | [Unconditional from 875](REVERSE.md), with [the improved upper endpoint](../../Orchard/ReverseUpper.lean) and [least threshold](../../Orchard/Threshold.lean) | Improve the charge and support bounds. The exact least threshold is unknown. |
| Low-defect spectrum | [Exact through 3n/2 from 50,000 points](../../research/translation/SpectrumResults.lean), including the second extremum and unique hole | Higher bands involving exterior points remain under study. |
| Pure deletion | [Maximum and real examples](../../research/translation/DeletionMaximum.lean) under the stated size condition | Covers deletion from a complete coset only. |
| Real upper bound from 75 | [Geometric draft](../../research/triples/geometry-audit.md) and [interface review](GEOMETRY.md) | The continuous Lean proof does not yet cover 75–874. |
| Real lower bound | [Orchard.cyclic_lower](../../Orchard/Lower.lean) for every positive size, from the [exact affine statistic](REAL.md) | Complete for all positive sizes. |
| Obstruction below 20 | [Nineteen.threshold_lower](../../Orchard/NineteenResult.lean) from 52 lines against $F(19)=51$ | The lower witness suffices to obstruct a smaller threshold. It does not prove equality from 20 or maximality at 19. |
| Real arrangement | [Euler identity, side incidence and exact Melchior error](ARRANGEMENT.md) | [Ordered runs](../../Orchard/TripleCredit.lean) include opening, nontriple and singleton refunds. Improve the local charges. |
| Real defects and edits | [Pair, cut and degree identities](DEFECTS.md), including the residue budget and largest-line cap | Sharpen the estimates at exceptional intersections. |
| Real cubic regions | [All smooth from 17 and small complement](../../Orchard/CubicUpper.lean), [quarter and spectral ranges](../../Orchard/RestoreUpper.lean) | [The angular branch at 75–89](../../Orchard/PencilProjection.lean) uses the [mean value proof](../../research/triples/pencil-mean.md). [Further angular tests](SMOOTH.md#additional-angular-ranges) cover 90–323 and small complements from 282. Each requires a sufficiently large smooth set. |
| Ordinary lines | [Kelly–Moser and extremal restrictions](DEFECTS.md#the-kellymoser-bound) | Complete the individual candidate exclusions. |
| Sets retaining at least 16 points of a projective image of the specified 19 | [Greatest value 55 at size 20](../../Orchard/NineteenOverlap.lean) | Does not determine the unrestricted 20-point maximum. |
| Finite values and exclusions | [S17–S23](SMALL_CASES.md) | Separate the original classifications, archived verdicts and live replays. The [matching proof](../../Orchard/KMGraphBound.lean) gives 47 and 59 as upper bounds at 18 and 20. [The odd bound](../../Orchard/OddHalf.lean) gives 53 at 19. [The saturated sector test](SMALL_CASES.md#three-saturated-sectors-at-19) reduces equality to an arc of seven to nine isolated points. The manuscript upper bounds 46, 52 and 58 remain open in Lean. |

## Real construction and obstruction

The [real entry](../../Orchard.lean) imports the reverse strip theorem.
[The real verifier](../../scripts/verify_real.py) checked 1,488 theorem
types and their transitive axioms in a separate Lean process. The
[optional targets](../../research/translation/SPECTRUM_LEAN.md) can be
built alongside it with `lake build Orchard OrchardSpectrum OrchardExtensions`.
The [proof guide](REAL.md) distinguishes the statement for positive sizes,
the 19-point obstruction and the [continuous theorem](REVERSE.md). The
[defect and retention proofs](DEFECTS.md) use the same real line count.
The [cubic regions](SMOOTH.md#real-upper-bounds-proved-here) no longer
assume a group law or fibre estimates. The audited import closure contains
515 local Lean files. The full baseline audit below runs independently
of this target.

## Checks on the 75 baseline and additions

The source baseline is `fa3bdf6`. The [merge](https://github.com/ky-reflection/orchard-problem/commit/7465b0781908a9dd84690e6f3dfcb2f94cb58118)
has the same tracked tree. It reported no configured GitHub checks.
All results below are local unless explicitly marked otherwise.

* **Finite reports.** The quick pass in a tracked-source export checked
  every integer 75–1399, 1,325 in all, with 905,665 size cases and
  2,879,863 positive quadratic comparisons. At 75–79 the split was
  293 incidence, 16 middle and 41 angular cases. See [the full ledger](FINITE.md).
* **Separate Lean suites.** The affine, defect, regional and auxiliary
  targets passed in fresh build directories. The recovered
  [folded order](../../research/triples/orchard_arc_gap.lean) and
  [additive transformations](../../research/triples/orchard_transform.lean)
  are independent results.
* **Single-cover tail.** [`OrchardTail.Cover.tail`](../../research/triples/orchard_tail_bridge.lean)
  gives `TailInput` for $n\ge809$ from the specified price-eight cover.
  `Cover.exclude` gives a contradiction at $n\ge1400$. Both print only
  the three standard axioms. The [run lists](../../Orchard/ArrangementRuns.lean) now
  give these partitions and counts. Their sharper charge remains open. The [independent proof](WHOLE.md) covers the entire range from 1,400. The number 809 here
  is a bound on this intermediate implication.
* **Class bounds.** [The new integer replay](../../research/triples/audit_primary_short.py)
  certifies ten primary bounds with 157 splitting nodes under the
  documented model assumptions. Its second pass covers 1,372,019 states
  and 135,227,371 possible first steps. [F-BOOK](FINITE.md#f-book--a-shorter-certificate-for-the-ten-nonzero-length-rows)
  gives the proof and the obligations for formal verification.
* **Small cases.** The default verifier, last 17-point reflected case,
  both full 18-point enumerations and 70 DRAT checks passed. See
  [the audit and its limits](SMALL_CASES.md). The DIMACS writers now
  preserve the archived LF bytes across platforms.

The forward allocation suite reproduced the three hulls byte for byte
and passed the additional label checks. The reverse integer allocations
also passed. The serial rebuild from tracked sources passed all 135
main-list files and nine historical routes. The [source audit](AUDIT.md)
found 506 axiom reports across those 144 files, all within the allowlist.

## Next proof

Use [crossing widths](RIMS.md#intersecting-strips) in both directions of an
ordered pair. Sum the score differences over the same system of strips,
retaining the mandatory omissions and the total defect degree.
See [the ledger](OBLIGATIONS.md) and [the real cubic proof](SMOOTH.md).
