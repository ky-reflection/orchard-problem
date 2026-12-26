# Reproducibility and Verification Guide

Run the verification commands below from the repository root. The historical research log records the individual searches and their intermediate inputs. Run its commands from `research/`. [Historical research log](REPRODUCE.txt)

## Clean checkout for v1.1.0

Use Git, [elan](https://github.com/leanprover/elan), and Python 3.12 or newer.
The Lean entry points and their Python auditors do not need the packages
for the historical searches. The checkout selects Lean **4.36.0** through
[lean-toolchain](../lean-toolchain) and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` through
[lake-manifest.json](../lake-manifest.json). Keep both files unchanged.
Use a new directory and check the commit against the published release metadata.

~~~sh
git clone --branch v1.1.0 --single-branch https://github.com/ky-reflection/orchard-problem.git orchard-v1.1.0
cd orchard-v1.1.0
git rev-parse HEAD
lean --version
lake exe cache get
lake build Orchard
lake build OrchardExtensions
lake build OrchardSpectrum
lake build OrchardStability
python -B scripts/audit_formalization.py
python -B scripts/verify_real.py
python -B scripts/verify_theorem_c.py
lake env lean --run scripts/replay_theorem_c.lean
~~~

The first cache command downloads external dependencies. A clean local
verification can reuse those exact dependency revisions and their compiled
libraries. Start without this project's `.lake/build`. A failure in any
command invalidates the run. The release reports come from local builds.
They are independent of any GitHub Actions status.

### Machine-readable verification

[The index](formalization/INDEX.md) maps the main mathematical statements
to declarations, source lines and their transitive axiom set. To export the
full dependency graph alone, run

~~~sh
python -B scripts/release_audit.py --output .lake/imports.json
~~~

To reproduce the combined JSON summary, capture each successful verifier's
standard output in UTF-8 as below. Check every command's exit status before
continuing. Use a shell that writes UTF-8 text, such as Bash or PowerShell 7.

~~~sh
python -B scripts/verify_real.py > .lake/realFinal.log
python -B scripts/verify_theorem_c.py > .lake/checkFinal.log
lake env lean --run scripts/replay_theorem_c.lean > .lake/replayFinal.log
python -B scripts/release_audit.py --logs .lake --output .lake/verification.json
~~~

The [exporter](../scripts/release_audit.py) reconciles source closure size,
selected theorem names, the formalization index and both axiom reports.
It records normalized source hashes, direct imports and replay exclusions.
The two verifiers overlap. Count distinct declaration names for a combined
total. The Phase 8.6 inventory includes Lean-generated constants and overlaps
with the named reports. Its counts are listed separately. The JSON is a summary of local logs, and its generation does not
recheck proofs. Use the build and kernel commands above for that purpose.

### What was checked

The public import roots are `Orchard`, `OrchardExtensions`, `research.translation`,
`research.phase86.Projective`, `research.phase86.Coset` and `research.phase86.GPSwitch`.
The last two are supplementary modules. The source scan follows their local imports,
including `triples` modules, and rejects proof placeholders, local axiom
declarations and native decision shortcuts on those paths. The transitive
axiom whitelist is `propext`, `Classical.choice` and `Quot.sound`.
Declarations using fewer axioms also pass. Some separate historical
arithmetic files outside these paths use native decisions. The repository
audit reports them separately.

The [public consumer](../scripts/verify_theorem_c.py) rechecks the
[full line profile](../research/translation/MultiplicityCollision.lean)
against counts indexed by natural numbers at least two. It quantifies over
all real affine lines in the no-four-collinear assertion, verifies both sides
of the 342-site example, and restates the unrestricted decoder threshold.
The sharpness claim is about fixed positive limits and universal eventual
success. It does not depend on choosing a value for an undecodable point set.

## Lean research targets

The default target is `Orchard`. To include the [defect spectrum](../research/translation/SPECTRUM_LEAN.md)
and [additional geometry and group action results](../OrchardExtensions.lean), use the pinned toolchain and run

```sh
lake build Orchard OrchardSpectrum OrchardExtensions OrchardStability
python -B scripts/audit_formalization.py
python -B scripts/verify_theorem_c.py
python -B scripts/projective_separation.py
python -B research/triples/audit_four62.py
```

The source audit checks links, reachability of the real-geometry files from
these entry points and the independent Std proof graph. The separation
script compares the generated certificate with the checked-in Lean data.
The extra local price table is independent of the main threshold proof.
For a first build, see the Mathlib cache setup below.

### Subquadratic stability

The optional `OrchardStability` target builds the [projective theorem](../research/phase86/Projective.lean)
and the earlier research modules it needs. The public verifier runs the
[expanded statement checks](../scripts/check_phase86.lean) and
[collects the axioms of all safe declarations](../scripts/audit_phase86.lean)
in the Phase 8.6 modules. For a separate rebuild of just the research proof
over the pinned dependencies, including a focused kernel replay, run

~~~sh
python -B scripts/verify_phase86.py --jobs 3
~~~

See the [proof guide](../research/phase86/README.md) for the meaning of each result.
The projective version normalizes homogeneous representatives before comparing
point sets. No line-size hypothesis is needed.

### Theorem C and canonical stability

[Theorem C](formalization/STABILITY.md) belongs to OrchardSpectrum. Its [Lean entry](../research/translation/PComplete.lean) has no extra premises.
The dedicated verifier builds the [sharpness examples and semantic audit](../research/translation/NestedCosets.lean),
then starts a new Lean process that imports it. It checks the fully explicit
entries for the original and canonical theorems against their stated
types and checks the axiom lists. The consumer restates the pair count,
the unrestricted reverse bound, uniqueness and the minimum edit distance. The core proof uses natural powers.
The semantic audit proves the equivalent formulation using the real
exponent 1.5001, the real ceiling and a translate of a finite subgroup.
A fresh checkout needs only the locked packages and Mathlib cache to
repeat the project build. See the [dependency map](../research/translation/C_LEAN.md).

The verifier also imports [the loss criterion](../research/translation/QuantizationLimit.lean)
and [critical examples](../research/translation/CriticalScale.lean).
It checks the [sparse incidence criteria](../research/translation/SparseIncidence.lean)
and restates the unconditional theorem for $D^3=o(n^4)$ using the raw line count.
The verifier also checks [projection arc rigidity](../research/translation/ARC_RIGIDITY.md)
using actual secants, explicit branch rates and a polynomial relation on the entire interval.
The consumer independently restates the [subcritical theorem](../research/translation/Subcritical.lean)
for $D/(n\sqrt n)\to0$. It uses the original triple count, quantifies the parent
as a projective point set, checks uniqueness before rounding and recomputes
the weight using both set differences. It checks the finite bound
$k(p,B)^{36}\le C\,|B|^{17}$ with a constant chosen before the parent and centre.

For the [critical band](../research/translation/CRITICAL_BAND.md) the consumer
defines an independent spectrum using all complete projective parents and
the raw line count. It checks nonemptiness, the Hausdorff limit and the
set of attainable offsets at prescribed point counts. It reconstructs
the open-ball weight and checks the success thresholds for plain rounding,
quadratic correction and the existence of any continuous additive correction.

For [exact collisions](../research/translation/EXACT_COLLISION.md) the consumer
checks the finite formula for every integer $k\ge3$, both raw line counts,
the exact adjacent weights and containment in the decoded parents.
It also checks failure at every index of an adversarial sequence and the
threshold with a completely unrestricted function of two natural numbers.

For an additional kernel replay, run this after the dedicated verifier.

~~~sh
lake env lean --run scripts/replay_theorem_c.lean
~~~

The [replay utility](../scripts/replay_theorem_c.lean) reads the local module
data, builds a base environment from the external imports only, rejects
local axiom declarations and passes the safe, non-partial declarations to
Lean.Replay. It lists excluded compiler auxiliaries and checks that the selected
entry points are theorem declarations in the resulting environment.
This reuses Lean's own kernel. A separate checker implementation is outside
the scope of this test.

## Real point sets and the cyclic lower bound

Use the pinned `lean-toolchain`, Lake and Python 3.12 or newer. The
[real verifier](../scripts/verify_real.py) needs no Python packages.
From the repository root run

```sh
python -B scripts/verify_real.py --cache
```

This command obtains the Mathlib dependencies listed by the imported
sources, builds [the entry](../Orchard.lean), and starts a new Lean
process to inspect definitions, theorem types and transitive axioms.
After the first fetch omit `--cache` to reuse the external dependencies.
See the [real proof guide](formalization/REAL.md) and [audit](formalization/AUDIT.md).
The numerical Std verification below has a different scope.

## Conditional threshold of 75

The [formalization audit](formalization/AUDIT.md) includes tracked-source
rebuilds, independent targets and the axiom allowlist. The
[small-case register](formalization/SMALL_CASES.md) identifies the precise
scope of the C++ and DRAT replays. The two DIMACS writers explicitly
use LF to preserve the archived hashes on Windows.

Use Lean 4.36.0 with its standard library and a Python environment with
NumPy and SciPy. The [verification guide](../research/triples/README.md)
gives the expected totals and the [audit guide](../research/triples/geometry-audit.md)
identifies the remaining assumptions. The following commands start
at the repository root and use a separate environment from the earlier
small-case verifier.

```sh
uv venv --python 3.13
source .venv/bin/activate
uv pip install -r research/triples/requirements.txt
python -B -u research/triples/verify.py --part quick
bash research/triples/verify_lean.sh --history
python -B -u research/triples/verify.py --part allocations
python -B -u research/triples/verify.py --part reverse
```

For 75–79 run `python -B research/triples/verify_75.py`.
It checks all [three ranges](../research/triples/threshold-75.md),
including the 16 class and overlap rows, the rank sums and the
41 angular cases. Use `--skip-flows` to reuse the label table
checked at 120. The [review guide](../research/triples/geometry-audit.md#additional-checks-for-75-through-79)
lists the external implications.

For 80–89 run `python -B research/triples/verify_80.py`.
This checks [the local and incidence argument](../research/triples/threshold-80.md)
and the [17 angular cases](../research/triples/fibres-80.md).
It compares the two cost algorithms at every price and size.
Add `--skip-flows` to reuse the allocations checked at 120.

For 90–119 run `python -B research/triples/verify_90.py`.
It checks both local tables, the full loss and interval certificates
and the independent bills for the [sector completion proof](../research/triples/threshold-90.md).
Use `--skip-flows` when the common label table has already been
checked. See the [scope of the numerical proof](../research/triples/threshold-90.md#what-the-checks-cover).

For 120–179 run `python -B research/triples/verify_120.py`.
It checks local prices, both label allocation directions, the
loss table, two different partition calculations and the scalar
intervals. Add `--skip-flows` to use the stored label bounds.
The [proof guide](../research/triples/threshold-120.md) specifies
the external assumptions.

For 180–191 run `python -B research/triples/verify_180.py`.
Add `--skip-flows` to read the proposed label ceilings without the
two new allocation passes. For 192–203 run `python -B research/triples/verify_192.py`.
For the earlier three-size extensions, use
`python -B research/triples/verify_204.py`, `verify_207.py` or
`verify_210.py` in the same directory. The independent geometry and
defect targets are `python -B research/triples/verify_plane.py` and
`python -B research/triples/verify_defect.py`.

The quick pass verifies the thirteen per-size reports, reading the eight
newest and regenerating the five earlier ones. It also checks the
middle and angular cases and their transitions to the incidence
calculation. The two
allocation passes take longer and include the comparison of newly
generated tables with the checked-in files. On Windows with Lean in
WSL and Python on the host, the complete run is
`pwsh -NoProfile -File research/triples/verify.ps1 -History`.
The historical verifier in `scripts/` has a different scope.

## Software Requirements for the Earlier Manuscript

- Python 3.12 with the eight pinned packages in [requirements.txt](../requirements.txt) (smoke-tested on Python 3.12).
- A C++20 compiler for `--replay-18`. The default compiler is `clang++`, and `CXX` overrides it.
- A local `drat-trim` binary built from upstream revision `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` of [marijnheule/drat-trim](https://github.com/marijnheule/drat-trim) for `--drat-trim`.
- Tectonic if compiling [docs/derivations.tex](derivations.tex) into `build/`.

Some exploratory probes require SciPy or the cited external `orchard-15` code. The release verifier uses the pinned Python environment above. [Historical research log](REPRODUCE.txt)

## Proposed threshold of 574

Run `lean research/orchard_descent.lean` from the repository root with Lean 4.36.0 and the standard library. The file prints the axioms of the numerical exclusion and conditional upper bound. See the [formal interface and reproduction steps](descent/README.md) for the four ranges, geometric hypotheses and six independent Python commands. Neither the historical release verifier nor this Lean file formalizes the entire real-plane theorem.

## Lean checks for the earlier manuscript

Use an existing Lean toolchain with the standard library. From the repository root, run the following command, tested with Lean 4.34.1.

```sh
lean research/orchard_threshold.lean
```

The file checks the vertex, face, and point-pair budgets, the extended-strip partner budget, the average pivot charge, the bounds on unions of up to fourteen components, the assigned-point bounds, the finite pair checks at sizes 3,426 through 3,649, finite checks for pivots with nineteen or fewer strips at sizes 3,426 through 3,463, finite triple checks at sizes 3,464 through 3,721, the final component-group checks at sizes 3,426 through 3,810, and the final cubic and conic estimates. The file also checks the arithmetic of the near-cubic exclusion criterion `n >= 9k + 36`, where `k` counts the points outside the smooth real locus of the cubic. The statements take the geometric incidence counts, strip-cover bounds, and cleared denominators as hypotheses. The manuscript gives those reductions. [Lean proof](../research/orchard_threshold.lean) · [Mathematical derivations](derivations.tex)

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
| `python scripts/verify.py` | Archived coverage check | Reads archived coverage and verdicts for 17, 19, and 20 points without repeating their full upstream enumerations |
| `python scripts/verify.py` | Live exact recomputation | Recounts exact projective lines for the 19-point 52-line and 20-point 57-line constructions and rechecks a polynomial identity used at 20 points and 59 lines |
| `--replay-18` | Live C++20 enumeration | Builds the C++20 checker and replays all seven supports (65,842,560 axis-order pairs per target) for both 47-line and 48-line targets at 18 points |
| `--replay-17-final` | Live exact algebra replay | Replays the last 41-line reflected-grid case at 17 points using the alternate normalization and exact algebra |
| `--drat-trim PATH` | Live CNF regeneration and proof check | Regenerates both CNF sets, checks original CNF hashes, and verifies all 70 archived DRAT certificates with `drat-trim` |

## Running the Release Verifier

This section covers the earlier manuscript and historical computations. The current Lean release uses the clean checkout workflow above.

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

## Verifying the 70 Archived DRAT Certificates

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

This step regenerates both sets of CNFs, verifies their hashes against the originals, and checks all 70 archived DRAT files. Of the 70 files, 68 cover selected subcases at 20 points and 58 lines, and 2 cover one retained order at 21 points and 65 lines with one file per slope.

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

The archive checks, both 18-point enumerations, the final 17-point case, and all 70 DRAT checks have been run on macOS with Python 3.12. A clean end-to-end regeneration of every exclusion at 17, 19, and 20 points remains to be demonstrated. The historical log records the searches behind the archives. [Historical research log](REPRODUCE.txt)

The DRAT checker establishes unsatisfiability of the regenerated formulas for the listed subcases. The manuscript contains the geometric reductions and the arguments that justify the case splits. Other exclusions use exact algebra and the C++ enumeration. [Mathematical derivations](derivations.tex)
