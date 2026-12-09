# Finite Cases of the Real Orchard Problem

Write `t3(n)` for the maximum number of lines containing exactly three of `n` distinct points in the real plane. This repository contains working proofs, archived computational records, and a local verification script for small values of `n`.

## Results

The working proof derives exact values for 17, 18, and 19 points by excluding configurations above the known constructions. At 20 points, it excludes 59 and 60, leaving two possible values. The manuscript also records partial analyses at 21–23 points. [Mathematical derivations](docs/derivations.tex)

| Points `n` | Result | Upper-bound cases excluded |
| --- | --- | --- |
| 17 | `t3(17) = 40` | 41 and 42 |
| 18 | `t3(18) = 46` | 47 and 48 |
| 19 | `t3(19) = 52` | 53 and 54 |
| 20 | `57 <= t3(20) <= 58` | 59 and 60 |

## Repository Layout

| Path | Role |
| --- | --- |
| [docs/derivations.tex](docs/derivations.tex) | Mathematical working proof and exploratory reductions |
| [docs/REPRODUCIBILITY.md](docs/REPRODUCIBILITY.md) | Verification commands, replay scope, and build steps |
| [docs/REPRODUCE.txt](docs/REPRODUCE.txt) | Historical research log with commands run from `research/` |
| [scripts/verify.py](scripts/verify.py) | Release verification script run from the repository root |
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

The default run checks archived coverage for 17, 19, and 20 points, recounts the exact 52-line and 57-line constructions, and rechecks a polynomial identity used in the 59-line exclusion at 20 points. Optional flags rerun the two 18-point enumerations, the final 17-point reflected-grid case, and the checks of all 70 archived DRAT certificates. The guide identifies which checks read archived verdicts and which recompute a result. [Reproducibility guide](docs/REPRODUCIBILITY.md)

## Existing Work

The arguments and lower-bound checks build directly on existing results in the literature.

- S. Burr, B. Grünbaum, and N. J. A. Sloane give the classical constructions, including the 52-line arrangement at 19 points. [The Orchard Problem (1974)](https://neilsloane.com/doc/ORCHARD/orchard.html)
- J. Csima and E. T. Sawyer give the ordinary-line bound used in the reductions. [There Exist 6n/13 Ordinary Points (1993)](https://doi.org/10.1007/BF02189318)
- The 17-point argument uses the public 15-point computation by Artificial Wasteland. [No Thirty-Second Row (2026)](https://artwaste.land/strata/no-thirty-second-row/)

Additional references appear in the bibliography of [docs/derivations.tex](docs/derivations.tex).
