# Reproducibility and Verification Guide

Run the verification commands below from the repository root. The historical research log records the individual searches and their intermediate inputs. Run its commands from `research/`. [Historical research log](REPRODUCE.txt)

## Software Requirements

- Python 3.12 with the eight pinned packages in [requirements.txt](../requirements.txt) (smoke-tested on Python 3.12).
- A C++20 compiler for `--replay-18`. The default compiler is `clang++`, and `CXX` overrides it.
- A local `drat-trim` binary built from upstream revision `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` of [marijnheule/drat-trim](https://github.com/marijnheule/drat-trim) for `--drat-trim`.
- Tectonic if compiling [docs/derivations.tex](derivations.tex) into `build/`.

Some exploratory probes require SciPy or the cited external `orchard-15` code. The release verifier uses the pinned Python environment above. [Historical research log](REPRODUCE.txt)

## Lean Check for the Global Threshold

Use an existing Lean toolchain with the standard library. From the repository root, run the following command, tested with Lean 4.34.1.

```sh
lean research/orchard_threshold.lean
```

The file checks the vertex, face, and point-pair budgets, the extended-strip partner budget, the average pivot charge, the bounds on unions of up to fourteen components, the assigned-point bounds, the finite pair checks at sizes 3,426 through 3,649, finite checks for pivots with nineteen or fewer strips at sizes 3,426 through 3,463, finite triple checks at sizes 3,464 through 3,721, the final component-group checks at sizes 3,426 through 3,810, and the final cubic and conic estimates. The file also checks the arithmetic of the near-cubic exclusion criterion `n >= 9k + 36`, where `k` counts the points outside the smooth real locus of the cubic. The statements take the geometric incidence counts, strip-cover bounds, and cleared denominators as hypotheses. The manuscript gives those reductions. [Lean proof](../research/orchard_threshold.lean) · [Mathematical derivations](derivations.tex)

The same Lean file checks the cyclic parity calculation and the pair-count implications for the small conic bounds. The manuscript proves the projection argument and records the occupancy ranges for sizes 20–23. [Conic bounds](derivations.tex)

## Eight replacements on the acnodal cubic

Run `python research/singular20_eight_replacements.py` from the repository root to replay the finite exclusion for configurations retaining twelve points of a closed twenty-point coset. The calculation uses the outside-concurrence result that can be reproduced with `python research/singular20_coset.py --reverse-pivot`. [Derivations for finite cosets](derivations.tex)

## Python Environment Setup

Create a fresh virtual environment with `uv` from the repository root and install the pinned requirements.

```sh
uv venv --python 3.12
source .venv/bin/activate
uv pip install -r requirements.txt
```

In a standard Python 3.12 virtual environment, the same pins are available via `python -m pip install -r requirements.txt`.

## Archived Verdict Checks vs. Rerun Enumerations

Each check in [scripts/verify.py](../scripts/verify.py) either inspects archived verdicts under [research/results/](../research/results/) or reruns a computation from source.

| Invocation | Mode | What it checks |
| --- | --- | --- |
| `python scripts/verify.py` | Exact arithmetic | Checks the threshold arithmetic, including the 3,306 through 3,436 residual and charge bounds |
| `python scripts/verify.py` | Archived coverage check | Reads archived coverage and verdicts for 17, 19, 20, and 22 points without repeating their full upstream enumerations |
| `python scripts/verify.py` | Live exact recomputation | Recounts exact projective lines for the 19-point 52-line and 20-point 57-line constructions and rechecks a polynomial identity used at 20 points and 59 lines |
| `--replay-18` | Live C++20 enumeration | Builds the C++20 checker and replays all seven supports (65,842,560 axis-order pairs per target) for both 47-line and 48-line targets at 18 points |
| `--replay-17-final` | Live exact algebra replay | Replays the last 41-line reflected-grid case at 17 points using the alternate normalization and exact algebra |
| `--drat-trim PATH` | Live CNF regeneration and proof check | Regenerates both CNF sets, checks original CNF hashes, and verifies all 6,838 archived DRAT certificates with `drat-trim` |

## Running the Release Verifier

Run the default archive coverage and exact construction checks from the repository root.

```sh
python scripts/verify.py
```

Replay the final 41-line reflected-grid case at 17 points (six-diagonal class 12970).

```sh
python scripts/verify.py --replay-17-final
```

Build the C++20 checker and replay all seven supports for both the 47-line and 48-line targets at 18 points. Use `--jobs N` to control concurrency across independent cases.

```sh
python scripts/verify.py --replay-18 --jobs 2
```

Override the default `clang++` compiler through `CXX` when another C++20 compiler is preferred.

```sh
CXX=g++ python scripts/verify.py --replay-18 --jobs 2
```

Each 18-point target covers 65,842,560 axis-order pairs. The replay verifies coverage and final verdicts. The current matcher can distribute exclusions differently between the matching and wiring stages.

## Verifying the 6,838 Archived DRAT Certificates

Check out the tested upstream revision of [marijnheule/drat-trim](https://github.com/marijnheule/drat-trim) in a sibling directory and compile it inside that checked-out directory.

```sh
git clone https://github.com/marijnheule/drat-trim.git ../drat-trim
(
  cd ../drat-trim || exit
  git checkout --detach 2e3b2dc0ecf938addbd779d42877b6ed69d9a985 &&
    cc -O2 -D_GNU_SOURCE drat-trim.c -o drat-trim
)
```

From the repository root, pass the compiled binary to `--drat-trim`.

```sh
python scripts/verify.py --drat-trim ../drat-trim/drat-trim --jobs 2
```

This step regenerates both sets of CNFs, verifies their hashes against the originals, and checks all 6,838 archived DRAT files. Of the 6,838 files, 6,836 cover selected subcases at 20 points and 58 lines, and 2 cover one retained order at 21 points and 65 lines with one file per slope. The verifier also recomputes the exact polynomial membership used in the positive-slope certificate for order 184360373.

## Combined Verification Command

All verifier options can be combined in one invocation from the repository root.

```sh
python scripts/verify.py --replay-18 --replay-17-final --drat-trim ../drat-trim/drat-trim --jobs 2
```

## Compiling the Manuscript

Compile [docs/derivations.tex](derivations.tex) with Tectonic from the repository root and place generated files under `build/`.

```sh
mkdir -p build
tectonic --outdir build docs/derivations.tex
```

## Tested Baseline and Known Limits

The archive checks, both 18-point enumerations, and the final 17-point case have run on macOS with Python 3.12. All 6,838 DRAT certificates have been replayed there across the successive checkpoints. A clean end-to-end regeneration of every exclusion at 17, 19, and 20 points remains to be demonstrated. The historical log records the searches behind the archives. [Historical research log](REPRODUCE.txt)

The DRAT checker establishes unsatisfiability of the regenerated formulas for the listed subcases. The manuscript contains the geometric reductions and the arguments that justify the case splits. Other exclusions use exact algebra and the C++ enumeration. [Mathematical derivations](derivations.tex)
