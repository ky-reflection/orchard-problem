# Finite Cases of the Real Orchard Problem

Write `t3(n)` for the maximum number of lines containing exactly three of `n` distinct points in the real plane. This repository contains a quantitative threshold for the orchard formula, working proofs for small values of `n`, and archived computations.

## Proposed threshold and Lean verification

The [current research draft](research/triples/README.md) proposes
`t3(n) = floor(n(n-3)/6) + 1` for **every integer n ≥ 258**.
The [Lean 4 theorem](research/triples/orchard_258.lean) excludes the
specified numerical input on this entire range. This is a conditional
result. A real configuration violating the bound must first be shown
to supply the input. The [audit guide](research/triples/geometry-audit.md)
identifies the geometric, combinatorial and computational steps that
still need independent review. The equality also requires the
[real construction](research/triples/cubic.md).

The finite checks cover each of the 1,142 integers from 258 through
1399. The [infinite tail](research/triples/orchard_all.lean) is a
separate proof for arbitrary integers from 1400 on. The
[reproduction instructions](docs/REPRODUCIBILITY.md#conditional-threshold-of-258)
include the generation and independent recheck of the profile tables.
The earlier [574 comparison](docs/descent/README.md) and
[469 extension](docs/descent/mesh-469.md) are available as overlapping
checks. The least possible continuous threshold remains open.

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
| [research/triples/](research/triples/) | Proposed threshold 258, geometric derivations, Lean proofs and exact verification scripts |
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
