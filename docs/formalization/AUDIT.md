# Baseline inventory and proof audit

[Status](STATUS.md) · [Proof map](PROOF_MAP.md) · [Libraries](LIBRARIES.md)

## Source inventory

The [75 release](https://github.com/ky-reflection/orchard-problem/commit/fa3bdf6ab64d42c568720d65b0473b5626d6f9fa)
contains 5,880 tracked files. The counts here refer to that snapshot,
before additions to the formalization register.

| Area | Contents at that revision | Role |
|---|---|---|
| [Current investigation](../../research/triples/) | 157 Lean, 153 Python, 97 Markdown, 56 CSV, 3 logs, 3 environment or runner files | Active conditional proof, independent results, overlapping older thresholds and exact checks |
| [Research sources](../../research/) excluding the two subtrees | 75 Python, 12 C++, 10 headers and 4 Lean | Small-case reductions, exact constructions, SAT models, enumeration and previous threshold proofs |
| [Results](../../research/results/) | 4,876 CSV, 154 gzip files, 133 JSONL, 96 JSON, 2 text files | Archived data and proofs. Only the specified subset comprises checked DRAT certificates. See [the replay ledger](SMALL_CASES.md). |
| [Earlier descent](../descent/) | 27 notes, 10 Python checks and 4 logs | Overlapping arithmetic and reusable strip lemmas. Some notes are extracts. |
| Remaining files | 1 LaTeX manuscript, 2 Markdown files, 2 text files, the release verifier and 2 Git configuration files | [Manuscript](../derivations.tex), [guide](../REPRODUCIBILITY.md), [historical log](../REPRODUCE.txt) and [release checks](../../scripts/verify.py) |

Every published file in the 469-file current investigation was compared
against the research drafts. With line endings normalized, 38 differed.
The differences were link destinations in 36 notes, terminal whitespace
in `orchard_384.lean`, and the location of the historical descent module
in the shell runner. In particular the 75 entry, primary and angular
checks and CSV data matched. The archive has self-contained historical
scripts where some drafts used machine-specific import paths. Retain
the published imports. The corrected sign in the [hole calculation](../descent/descent-376.md)
also takes precedence over earlier versions.

The additional drafts included 26 notes, 50 Python experiments, 6 CSV
files, 3 Lean sources, one JSON file, build products and logs. The old
93 interval is contained in [the 90 proof](../../research/triples/orchard_90.lean).
Two other lemmas have been recovered under [independent checks](../../research/triples/verify_auxiliary.py).
Claims on large smooth subsets at 64–74, longer arcs and experimental
ear and label bounds are regional or exploratory. They supply no
continuous extension. The earlier descent studies of pivots, multipliers,
linear series and cap refinements have overlapping ranges with distinct
geometric assumptions. No private drafts or extra data files are needed
to run the commands below.

## Import graph and trust

The [source audit](../../scripts/audit_formalization.py) checks the Std
module graph, order of the main and historical builds, membership of
the independent targets, and local inline Markdown links. At the 75
release the main list had 135 modules. Exactly 129 are in the import
closure of `triples.orchard_75`, counting the file itself. The remaining
six are `orchard_determinant`, `orchard_pencil_bound`, `orchard_pencil_grid`,
`orchard_pencil_shift`, `orchard_polyfan_sign` and `orchard_ring`. Import
closure overestimates the dependencies of a particular declaration.

The current main list adds [the finite matrix branch](../../research/triples/orchard_late.lean)
for 136 modules, 130 in the import closure. The audit also checks that
the public Lake targets do not transitively import the 267-281 certificates
in `orchard_near`, `orchard_chain_boxes` or `orchard_chain_rows`.

The independent targets overlap the main suite. Their inputs cannot be
inferred from the existence of a module.

The old [threshold arithmetic](../../research/orchard_threshold.lean)
has 20 uses of `native_decide`. It is outside the entry and all nine
optional historical routes. Replacing its computational trust is
necessary if a future theorem imports and relies on those decisions.
The current formal chain allows only `propext`, `Classical.choice` and
`Quot.sound`. Kernel reduction, integer scans and exact Lean proofs are
distinguished from native evaluation and external solvers. Text scans
and build logs serve as diagnostics. Inspect the actual declarations
and transitive `#print axioms` results as well.

## Reproduction from tracked sources

Use the [specified toolchain and Python dependencies](LIBRARIES.md).
Start with a fresh checkout, or from the repository root on a POSIX
shell use the following. The build path for Std is created afresh by
each runner. On Windows, use `--build-dir` with a different nonexistent
directory for each independent runner if the temporary directory is
restricted.

```sh
set -eu
out="$(mktemp -d)"
git archive --format=tar HEAD > "$out/src.tar"
tar -xf "$out/src.tar" -C "$out"
cd "$out"
python -B scripts/audit_formalization.py
python -B -u research/triples/verify_lean.py --history > std.log
python -B scripts/audit_formalization.py --std-log std.log
python -B research/triples/verify_plane.py
python -B research/triples/verify_defect.py
python -B research/triples/verify_regions.py
python -B research/triples/verify_auxiliary.py
python -B research/triples/audit_primary_short.py --full-book
python -B -u research/triples/verify.py --part quick
python -B -u research/triples/verify.py --part allocations
python -B -u research/triples/verify.py --part reverse
```

The log reader counts every requested axiom report, checks its contents
against the allowlist and requires all three 75 declarations and the
infinite tail. A log cannot substitute for executing Lean. The [Python
suite](../../research/triples/verify.py) compares regenerated hulls
byte-for-byte and verifies the reversed flow calculations separately.
It does not prove the applicability of their models. See [the numerical
ledger](FINITE.md) for the missing semantics and [the geometric review](GEOMETRY.md)
for simultaneous use of all prices and rows.

## Real entry and axiom check

In a separate fresh export with the [pinned toolchain](../../lean-toolchain)
and [manifest](../../lake-manifest.json), run

```sh
python -B scripts/verify_real.py --cache
```

The [real verifier](../../scripts/verify_real.py) reads only imports
reachable from `Orchard.lean`, retrieves their official Mathlib cache,
builds the entry, and starts a new Lean process to print definitions,
check types and audit the exact names and axiom lists. The original
numerical exclusions have their own Std build. The Mathlib cache supplies
third-party artifacts, with all project modules rebuilt from source.
The first integration check used 25 local modules and 18 direct Mathlib
imports. It succeeded with a fresh package directory and a separate
empty `MATHLIB_CACHE_DIR`. The manifest hash was checked before and
after retrieval. On Windows a foreign `C_INCLUDE_PATH` or `INCLUDE`
can conflict with the bundled Clang when building the Mathlib cache
executable. Clear those variables in the build process if required.

## Checks against overclaiming

* The [finite scalar proof](../../research/triples/orchard_scalar.lean)
  clears denominators. Verify their positivity and preserve the shifted
  argument after a removal. Do not substitute the unshifted coefficient.
* A zero mark for a singular original is compatible with an original
  column. Losing that column would change an incidence budget. A proof
  for arbitrary marked subsets does not by itself imply smooth closure.
* The [case of a closed coset](../../research/triples/cubic.md) uses
  bounds on multiplication fibres. Arbitrary finite abelian groups need
  not satisfy those geometric bounds.
* A compressed class certificate must bound the profit of every legal
  list. A maximizing list in a relaxation need not be a realizable
  configuration. A replay of a finite SAT branch alone cannot certify
  the reduction of all real configurations to that branch.
