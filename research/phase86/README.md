# Phase 8.6 · Subquadratic stability for the orchard problem

For a finite real point set of size $n$, let $t_3$ count lines containing **exactly** three points. Write

$$
D=\binom n2-3t_3,\qquad b=\max(1,\lceil D/n\rceil).
$$

There exist absolute positive integers $N,K$ such that for $n\ge N$ and $KD\le n^2$ the point set is within $1254b$ edits of a finite closed translate in the smooth real points of a line-free cubic. Either deletion or insertion counts as one edit. There is exactly one normalized projective point set of this kind within the bound. The curve, choice of origin and subgroup presentation are existential.

In particular, for any sequence with $n\to\infty$ and $D/n^2\to0$, the conclusion holds eventually. No uniform bound on the number of points on a line occurs in the statement. The proof gives very large constants and makes no claim about useful numerical thresholds.

## Lean entry points

All names in the table are in namespace `OrchardAudit86`.

| Declaration | Statement |
| --- | --- |
| [stability](Stability.lean) | Uniform finite estimate in the established `TheoremC.Conclusion` interface |
| [subquadratic](Stability.lean) | Sequence version using `Tendsto` |
| [canonical](Raw.lean) | Real affine input, raw line count, real ceiling, unique normalized parent |
| [raw_subquadratic](Raw.lean) | Sequence version of the raw statement |
| [projective_stability](Projective.lean) | Uniform estimate for normalized projective input |
| [projective_subquadratic](Projective.lean) | Projective sequence theorem with uniqueness |

The affine input type is `Finset (ℝ × ℝ)`. The projective version takes a finite set of homogeneous representatives. Each representative is normalized by $z=1$ on the affine chart, or by making the first nonzero coordinate among $x,y$ equal to one when $z=0$. The determinant count in [ChartCount.lean](ChartCount.lean) divides the number of ordered pairs on three-point lines by six. The theorem `Chart.clean.exact` identifies this count with the original affine statistic.

[The independent statement checks](../../scripts/check_phase86.lean) unfold the subgroup and translate, closure under the third intersection including repeated arguments, raw defect, and both directions of the edit count. See also [the original curve and point types](../../Orchard/CubicStar.lean) and [the project definitions of budget and parent](../translation/TheoremCTail.lean).

## Reproduction

Use the pinned [Lean toolchain](../../lean-toolchain) and [Lake manifest](../../lake-manifest.json) with the corresponding mathlib cache. From the repository root, build the optional target and check its statements.

```sh
lake build OrchardStability
lake env lean scripts/check_phase86.lean
lake env lean scripts/audit_phase86.lean
```

For an isolated build with kernel replay, run

```sh
python scripts/verify_phase86.py --jobs 3
```

The process builds the required existing Lake modules, compiles the research sources into a temporary directory in dependency order, checks printed axioms and the six entry points in a fresh Lean process, then [replays the local import closure in the Lean kernel](../../scripts/replay_phase86.lean). The temporary outputs are removed on exit. The published default Lake targets remain unchanged.

If the Lake dependencies are already built at the matching revision, the second stage can also be run directly.

```sh
lake env python scripts/verify_phase86.py --prebuilt --jobs 3
```

The axiom allowlist consists of `propext`, `Classical.choice`, and `Quot.sound`. Replay checks local declarations over the external import environment. It skips compiler-generated unsafe or partial implementation constants and reports their names. It rejects local axioms and requires the listed public results to be present as theorems in the replayed kernel environment. This is a Lean kernel replay, not an independent implementation of Lean.

## Reading the proof

1. **Small traces on failure.** [Bridge](Bridge.lean) applies the existing [cubic recovery theorem](../translation/Phase7Recovery.lean) and [conic bound](../phase81/Geometry.lean). [Loss](Loss.lean) turns them into a single support size bound $102b$. The earlier conditional helper `stability_if` in Bridge is unused by the final proof.
2. **Nonlinear supports.** [PacketSelect](PacketSelect.lean) produces four representatives in an ordered block. [PacketBox](PacketBox.lean) gives a common finite envelope for every use of a fixed pair. [GPActualPackets](GPActualPackets.lean) uses the intersection bound to limit reuse. The sweep in [GPArcCost](GPArcCost.lean) and [GPArcDyadic](GPArcDyadic.lean) bounds the second moment of the number of eligible starts. [GPClosure](GPClosure.lean) sums the actual strip losses for the original point set.
3. **Local grids.** [PoleStepWeave](PoleStepWeave.lean) propagates the original regular strips using transverse orientations. [Mixed](Mixed.lean) excludes the line-plus-conic case. The shared slots would contribute at least seven points on the old conic, while the transverse strip can supply at most six. [GridCover](GridCover.lean) constructs the three-axis grids.
4. **Concurrent axes (AP).** [APGeoGauge](APGeoGauge.lean) supplies local coordinates. [HoleFirst](HoleFirst.lean) and [HoleBatch](HoleBatch.lean) treat the first radius with sufficiently many missing sites. [AnchorDepth](AnchorDepth.lean) pays for the neighborhoods of bad columns. [AnchorActual](AnchorActual.lean) returns the estimate for actual three-point lines.
5. **Nonconcurrent axes (GP).** [FiberGap](FiberGap.lean) bounds the apparent widths of competing axes, and [FiberTotal](FiberTotal.lean) excludes alternating colors. [RibbonGP](RibbonGP.lean) constructs the schedule by sweeping real lines in rank bands. [PoleStepGlobal](PoleStepGlobal.lean) chooses a common chart and applies the pole graph and richness estimates. The construction uses no geometric cutting theorem as an axiom.
6. **Quantifiers and disjointness.** [Partition](Partition.lean) assigns a line to AP when it has a concurrent radius-four witness. Every remaining covered line has a GP witness. [Stability](Stability.lean) fixes the accuracy, then the radius, then the strip length and the two thresholds. The missing set is charged in the AP estimate and again in the count of all triples. The call to `select_thresholds` uses twice the accuracy parameter for this reason.
7. **Projective transport.** [Transport](Transport.lean) pulls back the cubic and its differential under a shear. [TransportStar](TransportStar.lean) transports the chord, tangent and flex cases, including normalized points at infinity. [Projective](Projective.lean) pulls back the parent and proves uniqueness in the original chart.

The proof uses the repository's established recovery results. [Coset](Coset.lean) and [GPSwitch](GPSwitch.lean) are auxiliary results compiled by the verifier outside the import closure of the projective theorem.
