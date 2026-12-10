# Finite Cases of the Real Orchard Problem

Write `t3(n)` for the maximum number of lines containing exactly three of `n` distinct points in the real plane. This repository contains a quantitative threshold for the orchard formula, working proofs for small values of `n`, and archived computations.

## Results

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

At 19 points the formula gives 51 and the maximum is 52. The least threshold for the formula to hold at every subsequent size is therefore at least 20. A 58-line configuration on 20 points can have at most ten points on any nondegenerate conic. The conic bound uses the cyclic order of chord involutions and a count of pairs left outside three-point lines. [Conic bounds](docs/derivations.tex)

At 20 points, any configuration retaining at least 12 points of a closed 20-point coset on a singular irreducible cubic has at most 57 three-point lines. The eight-replacement verification uses a finite graph on outside intersections of the original coset's lines. [Verification program](research/singular20_eight_replacements.py)

At 20 points and 58 lines, all eight supports in the chart based on an ordinary pair of leaves are excluded, including all 10,176 canonical rows of support `9`. Together with the four-point-line exclusion, this leaves six ordinary graphs. For the `2+3+3` singleton support, the audits exclude all 1,268 rows at both degrees one and three. The `4+4` singleton audits exclude all 1,443 rows at both degrees one and three. The `2+2+4` singleton audits exclude all 2,862 rows at both degrees one and three. For the singleton support `3+5`, the audits exclude the first 636 rows at degree one and the first 690 at degree three, out of 3,024 rows for each degree. [Reproduction commands](docs/REPRODUCE.txt)

At 22 points and 73 lines, four of the eight grid supports are excluded. These cover 49,280 canonical rows. The completed checkpoint audits cover the full `2+2+5` and `2+3+4` supports. [Reproduction commands](docs/REPRODUCE.txt)

## Repository Layout

| Path | Role |
| --- | --- |
| [docs/derivations.tex](docs/derivations.tex) | Mathematical working proof and exploratory reductions |
| [docs/REPRODUCIBILITY.md](docs/REPRODUCIBILITY.md) | Verification commands, replay scope, and build steps |
| [docs/REPRODUCE.txt](docs/REPRODUCE.txt) | Historical research log with commands run from `research/` |
| [scripts/verify.py](scripts/verify.py) | Release verification script run from the repository root |
| [research/orchard_threshold.lean](research/orchard_threshold.lean) | Lean proofs of the general threshold's arithmetic bounds |
| [requirements.txt](requirements.txt) | Eight pinned Python packages smoke-tested on Python 3.12 |
| [research/](research/) | Python and C++ research sources |
| [research/results/](research/results/) | Archived verdicts, tables, and DRAT certificates |

## Quick Verification

Set up Python 3.12 with `uv` and run the default verifier from the repository root.

```sh
uv venv --python 3.12
source .venv/bin/activate
uv pip install -r requirements.txt
python scripts/verify.py
```

The default run checks the threshold arithmetic and archived coverage for 17, 19, 20, and 22 points. It recounts the exact 52-line and 57-line constructions and rechecks a polynomial identity used in the 59-line exclusion at 20 points. Optional flags rerun the two 18-point enumerations, the final 17-point reflected-grid case, and the checks of all 6,838 archived DRAT certificates. [Reproducibility guide](docs/REPRODUCIBILITY.md)

## Existing Work

The arguments and lower-bound checks build directly on existing results in the literature.

- S. Burr, B. Grünbaum, and N. J. A. Sloane give the classical constructions, including the 52-line arrangement at 19 points. [The Orchard Problem (1974)](https://neilsloane.com/doc/ORCHARD/orchard.html)
- B. Green and T. Tao prove the orchard formula for sufficiently large `n` and give the covering and partition results used in the numerical threshold. [On Sets Defining Few Ordinary Lines (2013)](https://arxiv.org/abs/1208.4714)
- J. Csima and E. T. Sawyer give the ordinary-line bound used in the reductions. [There Exist 6n/13 Ordinary Points (1993)](https://doi.org/10.1007/BF02189318)
- The 17-point argument uses the public 15-point computation by Artificial Wasteland. [No Thirty-Second Row (2026)](https://artwaste.land/strata/no-thirty-second-row/)

Additional references appear in the bibliography of [docs/derivations.tex](docs/derivations.tex).
