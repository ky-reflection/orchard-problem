# Finite Cases of the Real Orchard Problem

Write `t3(n)` for the maximum number of lines containing exactly three of `n` distinct points in the real plane. This repository contains a quantitative threshold for the orchard formula, working proofs for small values of `n`, and archived computations.

## Results

For every `n >= 5,666`, the working proof gives `t3(n) = floor(n(n-3)/6) + 1`. It uses Green–Tao's triangular strips and combines overlapping marked intervals around exceptional dual vertices and nontriangular faces to find a nonlinear component carrying enough points for a second pair count. Counting outside pairs for groups of up to five components limits their combined size. Five cubics in the long-strip cover share the pivot, and a group containing a conic has smaller total degree. In the low-charge cases, assigning each point to one component lets the union bound control the total directly. Using only long strips in the final cover saves degree and ties each conic to a line containing at least five points. Near the threshold, the pivot choice also counts how often other long strips miss it. The same incoming-miss count also bounds the loss of repeated intersections at the pivot. The arithmetic bounds for the global threshold are checked in Lean. If `k >= 1` of the `n` points lie outside the smooth real locus of one irreducible cubic and `n >= 9k + 36`, the total is strictly below the formula. [Mathematical derivations](docs/derivations.tex) · [Lean proof](research/orchard_threshold.lean)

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

The default run checks the threshold arithmetic and archived coverage for 17, 19, and 20 points, recounts the exact 52-line and 57-line constructions, and rechecks a polynomial identity used in the 59-line exclusion at 20 points. Optional flags rerun the two 18-point enumerations, the final 17-point reflected-grid case, and the checks of all 70 archived DRAT certificates. The guide identifies which checks read archived verdicts and which recompute a result. [Reproducibility guide](docs/REPRODUCIBILITY.md)

## Existing Work

The arguments and lower-bound checks build directly on existing results in the literature.

- S. Burr, B. Grünbaum, and N. J. A. Sloane give the classical constructions, including the 52-line arrangement at 19 points. [The Orchard Problem (1974)](https://neilsloane.com/doc/ORCHARD/orchard.html)
- B. Green and T. Tao prove the orchard formula for sufficiently large `n` and give the covering and partition results used in the numerical threshold. [On Sets Defining Few Ordinary Lines (2013)](https://arxiv.org/abs/1208.4714)
- J. Csima and E. T. Sawyer give the ordinary-line bound used in the reductions. [There Exist 6n/13 Ordinary Points (1993)](https://doi.org/10.1007/BF02189318)
- The 17-point argument uses the public 15-point computation by Artificial Wasteland. [No Thirty-Second Row (2026)](https://artwaste.land/strata/no-thirty-second-row/)

Additional references appear in the bibliography of [docs/derivations.tex](docs/derivations.tex).
