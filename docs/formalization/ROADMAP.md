# Formalizing the real orchard problem

[Status](STATUS.md) · [Proof map](PROOF_MAP.md) · [Obligations](OBLIGATIONS.md) · [Audit](AUDIT.md) · [Libraries](LIBRARIES.md)

Let $S$ be a finite subset of $\mathbb R^2$. The statistic is the number of
**distinct affine lines** $\ell$ with $|S\cap\ell|=3$. A four-point line
contributes zero. The target value for $n\ge3$ is
$F(n)=\lfloor n(n-3)/6\rfloor+1$.

[The continuous real theorem](REVERSE.md) has a complete proof for
$n\ge875$. The former tail beginning at 1,400 is covered.
The sharper target at 75 remains under review.

## Acceptance criteria

1. Define the statistic on every finite set, including collinear sets. Represent
   each geometric line once. Prove the ordered-pair decomposition, including
   lines containing more than three originals.
2. Exhibit an actual set of cardinality $n$ and value $F(n)$ using the
   [cyclic construction](../../research/triples/cubic.md). This gives
   nonemptiness and a lower bound independently of the upper bound.
3. For each $S$ with $75\le |S|$, prove the upper bound with no assumptions
   about arrangements, curves, prices, solver output or a reduction.
   Combine with step 2 to show that $F(n)$ is the greatest attainable value.
   An integer contradiction conditioned on a map out of a hypothetical
   violation is an intermediate result.
4. Check the [independent work](SMALL_CASES.md), including exact constructions
   and the semantics and exhaustiveness of finite exclusions. Preserve
   counterexamples and correct any overstatement found in the manuscripts.
5. Build from tracked sources and pinned dependencies. Inspect the actual
   statement and axioms of every final entry. Keep the ordinary Lean trust
   boundary described in the [audit](AUDIT.md).
6. After the previous obligations close, investigate the first unresolved
   predecessor and extend the continuous range. To certify optimality at $N$,
   also exhibit a failure at $N-1$. Then resolve the remaining small sizes.

## Order of work

| Milestone | Deliverable | Evidence to retain |
|---|---|---|
| Baseline | Classify previous work and recover independent proofs | Source audit, import graph, interval ledger, clean runs |
| Integration | Pinned Lean, Lake and Mathlib in a separate target with the Std modules | Versioned manifest and real specializations of the existing algebra |
| Real points | A direct definition and a chart for a finite homogeneous set | Line uniqueness, exact intersections, chart invariance |
| Construction and budget | Unconditional lower bound and necessary inequalities on real violations | Ordered-pair counts, residue arithmetic, defect parity, line caps |
| Curves and arrangements | One incidence family, cubic completion and genuine local paths | [Geometry](GEOMETRY.md), [finite interfaces](FINITE.md) |
| Upper bounds | Infinite tail first, then finite ranges with all inputs produced | Each interval's smallest real entry with its dependencies |
| Small cases | Verify and connect each published claim on its own terms | [Small-case ledger](SMALL_CASES.md) |
| Further descent | Successive improvements after the existing results are formalized | Updated bounds and an explicit predecessor obstruction |

A stronger proof may replace several rows. Record the theorem that subsumes
them and its domain. Old tables remain useful as independent checks. New
enumeration of point sets or line orders is outside the current route.

## Starting points for review

* Read the [main research index](../../research/triples/README.md) for the
  detailed interval list and the [geometric checklist](../../research/triples/geometry-audit.md)
  for the local hypotheses at each transition.
* The [earlier manuscript](../derivations.tex), [descent notes](../descent/README.md)
  and [reproduction guide](../REPRODUCIBILITY.md) retain the overlapping
  arguments and the finite evidence. Their numerical thresholds identify
  stages of research. They carry different assumptions.
* Stable identifiers in [the ledger](OBLIGATIONS.md) refer to mathematical
  obligations even if a module is reorganized. A completed file or a passing
  script alone does not close an obligation.
