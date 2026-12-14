# Finite Cases of the Real Orchard Problem

Write `t3(n)` for the maximum number of lines containing exactly three of `n` distinct points in the real plane. This repository contains a quantitative threshold for the orchard formula, working proofs for small values of `n`, and archived computations.

## Proposed threshold and Lean verification

The [current research draft](research/triples/README.md) proposes
`t3(n) = floor(n(n-3)/6) + 1` for **every integer n ≥ 68**.
The [72–74 extension](research/triples/threshold-72.md) uses the flex
price, a joint bound for two cubic curves and a separate packing
estimate. Its [Python replay](research/triples/verify_72.py) checks
the numerical implications under the stated geometric hypotheses.
The [calculation at 60–71](research/triples/frontier60.md) covers
69–71 using [chord and class bounds](research/triples/middle60.md)
and [defect parity at 70](research/triples/even70.md). The
[quadrilateral argument](research/triples/corner68.md) excludes
738 triple lines at 68, giving the conditional maximum 737.
The [replay](research/triples/verify_frontier60.py) leaves open
cases at every size from 60 through 67.

From 75 onward the [Lean 4 theorem](research/triples/orchard_75.lean) excludes the
specified numerical input for every n ≥ 75. This is a conditional
result. A real configuration violating the bound must first be shown
to supply the input. The [audit guide](research/triples/geometry-audit.md)
identifies the geometric, combinatorial and computational steps that
still need independent review. The equality also requires the
[real construction](research/triples/cubic.md).

The [75–79 argument](research/triples/threshold-75.md) splits
350 size pairs into [293 incidence cases](research/triples/every-path-n.csv),
[16 cases using overlap on a primary curve](research/triples/path_middle.csv)
and [41 angular cases](research/triples/fibres-75.md).
A [bound on chords of an ordered segment](research/triples/segment.md)
limits how many vertices a single class can carry.
The [80–89 argument](research/triples/threshold-80.md) combines a
boundary curvature estimate with a projective obstruction at an
ordinary corner. The [per-size report](research/triples/every-curve-n.csv)
covers 697 size pairs. For the 17 largest remaining pairs a
[character on a cubic](research/triples/fibres-80.md) restricts
the two ends of an arc and the position of a common partner.
The [90–119 argument](research/triples/threshold-90.md) uses a cubic
through eight intersections to complete a missing triangular sector.
It also pairs the two ends of a boundary triangle. The [local
rules](research/triples/polyfan_80.md) and [per-size report](research/triples/every-close-n.csv)
give the new prices and checks.
The [120–179 argument](research/triples/threshold-120.md) constructs
a cubic from three adjacent regular stars. It counts the six immediate
neighbours of the retained vertices on each integral cubic. The
[local proof](research/triples/fan-stars.md) and the
[per-size audit](research/triples/every-fan-n.csv) document this step.
The [180–191 argument](research/triples/threshold-180.md) uses a graph
of shared pivots and counts adjacent triangles by sector. It also
uses the direct quarter bound for large smooth subsets.
The [192–203 argument](research/triples/threshold-192.md) combines
coverage and recognition on the same paths. It also uses adjacent
mixed triples to force a cost at the two other pivots.

The finite checks cover each of the 1,325 integers from 75 through
1399. The [infinite tail](research/triples/orchard_all.lean) is a
separate proof for arbitrary integers from 1400 on. The
[reproduction instructions](docs/REPRODUCIBILITY.md#conditional-threshold-of-75)
include the generation and independent recheck of the profile tables.
The [defect graph](research/triples/defect.md) and the
[affine geometry](research/triples/plane.md) have separate checks.
The earlier [574 comparison](docs/descent/README.md) and
[469 extension](docs/descent/mesh-469.md) are available as overlapping
checks. The least possible continuous threshold remains open.

Two direct bounds apply when an integral cubic has `m` smooth
originals and there are `k ≥ 1` other points. The [energy
argument](research/triples/quarter.md) works at `m ≥ 70` and
`m ≥ 4k + 14`. [Three reflections and a cyclic projection](research/triples/spectrum.md)
give a second region `70m ≥ 239k + 10200` and tests using local
defect degrees. They have [separate Lean checks](research/triples/verify_regions.py)
and do not settle the full range below 75.

## Earlier manuscript results

The working proof gives `t3(n) = floor(n(n-3)/6) + 1` for every `n >= 3,306`. Extending triangular strips recovers only regular triple points. The upper bound combines a charge for nontriple pairs with intersection counts between the cubic covers of different pivots. At the lower end, Cayley–Bacharach constrains the common intersections. For a pair of covers sharing one cubic, ideal membership forces a cap-four pivot on a nonshared cubic to use that cubic when the off-shared intersection has at most nine unused slots. With ten unused slots, the same argument allows at most one exceptional pivot. The degree-57 products associated with a shared cubic give linear series that bound the number of pivots using it. The release verifier checks the residual and charge inequalities from 3,306 through 3,436. The larger-size arithmetic is also covered by the Lean check. If `k >= 1` points lie outside the smooth real locus of an irreducible cubic and `n >= 9k + 36`, the number of three-point lines is strictly below the formula. [Mathematical derivations](docs/derivations.tex) · [Lean proof](research/orchard_threshold.lean)

In the smallest size range, a line or conic accounts for the failure of exact ideal membership in the off-shared complete intersection. Multiplication by its equation bounds the number of pivots that can fail to use a cubic containing them. The rich-line pair budget bounds the dimension of the linear series for degree-57 products. [Mathematical derivations](docs/derivations.tex) · [Release verifier](scripts/verify.py)

If a real cubic contains all but one point, the formula is an upper bound
for every even `n >= 22` and every odd `n >= 27`. The proof combines
parity of the ordinary degrees with the matching through the outside point.
The separate 20-point result covers cubic occupancy of nineteen points.
[Mathematical derivations](docs/derivations.tex)

The working proof derives exact values for 17, 18, and 19 points by excluding configurations above the known constructions. At 20 points, it excludes 59 and 60, leaving two possible values. The manuscript also records partial analyses at 21–23 points. [Mathematical derivations](docs/derivations.tex)

| Points `n` | Result | Upper-bound cases excluded |
| --- | --- | --- |
| 17 | `t3(17) = 40` | 41 and 42 |
| 18 | `t3(18) = 46` | 47 and 48 |
| 19 | `t3(19) = 52` | 53 and 54 |
| 20 | `57 <= t3(20) <= 58` | 59 and 60 |

At 19 points the formula gives 51 and the maximum is 52. The least threshold for the formula to hold at every subsequent size is therefore at least 20.

## Repository Layout

| Path | Role |
| --- | --- |
| [docs/derivations.tex](docs/derivations.tex) | Mathematical working proof and exploratory reductions |
| [docs/REPRODUCIBILITY.md](docs/REPRODUCIBILITY.md) | Verification commands, replay scope, and build steps |
| [docs/REPRODUCE.txt](docs/REPRODUCE.txt) | Historical research log with commands run from `research/` |
| [scripts/verify.py](scripts/verify.py) | Release verification script run from the repository root |
| [research/triples/](research/triples/) | Conditional threshold 68, geometric derivations, Lean proofs and exact verification scripts |
| [research/triples/verify.py](research/triples/verify.py) | Finite checks, table reconstruction and reverse allocations |
| [research/orchard_descent.lean](research/orchard_descent.lean) | Lean arithmetic for the proposed 574 threshold |
| [docs/descent/](docs/descent/) | Derivations, assumptions and checks for the weighted incidence method |
| [research/orchard_threshold.lean](research/orchard_threshold.lean) | Earlier arithmetic checks including the main ranges starting at 3,426 |
| [requirements.txt](requirements.txt) | Eight pinned Python packages smoke-tested on Python 3.12 |
| [research/](research/) | Python and C++ research sources |
| [research/results/](research/results/) | Archived verdicts, tables, and DRAT certificates |

## Quick Verification

For the current threshold use the [separate verification suite](research/triples/README.md#reproduce).
The following commands run the earlier manuscript and archived small-case checks.

Set up Python 3.12 with `uv` and run the default verifier from the repository root.

```sh
uv venv --python 3.12
source .venv/bin/activate
uv pip install -r requirements.txt
python scripts/verify.py
```

The default run checks the threshold arithmetic and archived coverage for 17, 19, and 20 points, recounts the exact 52-line and 57-line constructions, and rechecks a polynomial identity used in the 59-line exclusion at 20 points. Optional flags rerun the two 18-point enumerations, the final 17-point reflected-grid case, and the checks of all 70 archived DRAT certificates. The guide identifies which checks read archived verdicts and which recompute a result. [Reproducibility guide](docs/REPRODUCIBILITY.md)

## Existing Work

The arguments and lower-bound checks build directly on existing results in the literature.

- S. Burr, B. Grünbaum, and N. J. A. Sloane give the classical constructions, including the 52-line arrangement at 19 points. [The Orchard Problem (1974)](https://neilsloane.com/doc/ORCHARD/orchard.html)
- B. Green and T. Tao prove the orchard formula for sufficiently large `n` and give the covering and partition results used in the numerical threshold. [On Sets Defining Few Ordinary Lines (2013)](https://arxiv.org/abs/1208.4714)
- J. Csima and E. T. Sawyer give the ordinary-line bound used in the reductions. [There Exist 6n/13 Ordinary Points (1993)](https://doi.org/10.1007/BF02189318)
- The 17-point argument uses the public 15-point computation by Artificial Wasteland. [No Thirty-Second Row (2026)](https://artwaste.land/strata/no-thirty-second-row/)

Additional references appear in the bibliography of [docs/derivations.tex](docs/derivations.tex).
