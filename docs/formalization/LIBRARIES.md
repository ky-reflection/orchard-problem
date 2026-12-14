# Library and toolchain register

[Audit](AUDIT.md) · [Obligations](OBLIGATIONS.md)

## Reproducible baseline

The [Std runner](../../research/triples/verify_lean.py) uses Lean **4.36.0**
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), with Lake
`5.0.0-src+611c117` in the distribution. It needs no third-party Lean
dependencies. The finite replay uses Python 3.13.1 with
[NumPy 2.4.6 and SciPy 1.17.1](../../research/triples/requirements.txt).
The historical release verifier uses Python 3.12.11 with
[separate pinned packages](../../requirements.txt). Keep these two
environments independent. For exact replay of the small cases see
[the evidence register](SMALL_CASES.md) and the
[compiler and certificate requirements](../REPRODUCIBILITY.md#software-requirements-for-the-earlier-manuscript).

## Pinned Mathlib integration

The [v4.36.0 release](https://github.com/leanprover-community/mathlib4/releases/tag/v4.36.0)
resolves to [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
and [pins Lean 4.36.0](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/lean-toolchain).
The [Lake configuration](../../lakefile.toml) and [manifest](../../lake-manifest.json)
fix this revision and all eight transitive packages. The
[real adapters](../../Orchard/RealAdapters.lean) instantiate the Std
ring identity, ordered matrix and weighted certificate with Mathlib
reals. The library permits non-module imports for compatibility with the
original Std sources. [The real proof](REAL.md) also uses the
trigonometric functions, finite sets, intermediate value theorem and
`ZMod` from this pinned dependency. The source paths below were checked
in the tree at that revision.
They are candidates for specific obligations. Existence of a module
does not establish a usable theorem in this project.

| Area | Candidate modules under `Mathlib` | Assumptions to check |
|---|---|---|
| Affine and projective geometry | `LinearAlgebra.AffineSpace.AffineSubspace.Basic`, `LinearAlgebra.Projectivization.Basic`, `LinearAlgebra.Projectivization.Collinear` | Nonzero representatives, quotient equivalence, directions at infinity and the exact affine chart |
| Orientation and adjacency | `Analysis.Convex.Between`, `Analysis.Convex.BetweenList`, `Order.Circular`, `Order.Circular.ZMod` | Strict versus weak betweenness, antipodal identification, orientation and equal endpoints |
| Arrangements | `Combinatorics.SimpleGraph.Dart`, `Combinatorics.SimpleGraph.Walk.Basic` | A simple graph can lose parallel arcs. Use actual directed segments and a rotation permutation when this matters. |
| Matrix and polynomial reasoning | `LinearAlgebra.Matrix`, `RingTheory`, [existing elimination](../../research/triples/plane.md) | Check total degree, real coefficients, nonproportionality and line factors. The existing pair bound already uses total degree. |
| Cubic group | `AlgebraicGeometry.EllipticCurve.Weierstrass`, `AlgebraicGeometry.EllipticCurve.Affine.Point` | A general real integral plane cubic must first be put in an applicable form. Track singular points, normalization, real components and the collinear sum. |
| Finite groups | `Data.ZMod.Basic`, `GroupTheory.FiniteAbelian.Basic`, `Combinatorics.Additive.Energy` | Positive modulus for finite cardinalities, ordered quadruples and additive notation |
| Characters and arcs | `Algebra.Group.AddChar`, `Analysis.Fourier.FiniteAbelian.Orthogonality`, `Analysis.Fourier.FiniteAbelian.PontryaginDuality`, `Topology.Instances.AddCircle.Real` | Character codomain, nontriviality, normalization of transforms and branch cuts |

## External work considered

The following repository revisions were inspected for provenance. They
are Apache-2.0 projects. No proof from a development branch is used as
an axiom. Any future adaptation needs source attribution and a local
build and axiom check.

* [add-combi at e9e0a67](https://github.com/leanprover-community/add-combi/tree/e9e0a67d2cbe745761df8c95eea029a735c2b509)
  uses Lean 4.37.0-rc1. Check the corresponding Mathlib energy or
  sumset result before porting newer proofs.
* [openai/math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean)
  uses Lean 4.34.1. Its [filtered-plane argument](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Algebra/Determinantal/FilteredPlane.lean)
  involves hypotheses about a polynomial filtration. The Std affine bound
  avoids that dependency. The [Snaky checker](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Combinatorics/SnakyCertificate/Main.lean)
  is relevant to validating caches in certificate replay.
* [formal-conjectures at 81d5b5b](https://github.com/google-deepmind/formal-conjectures/tree/81d5b5bf297e57ff74092ef558d6667814c5809c)
  uses Lean 4.33.1. A formal question is not a proof of its answer.
* [Mathlib PR 16074](https://github.com/leanprover-community/mathlib4/pull/16074)
  on combinatorial maps was closed without merging, with head
  `2b154fb93c498d33df78f9a0429da9356848e6d7`. The pinned tree has
  graph darts. A plane embedding or a projective Euler formula cannot
  be inferred from that API.
