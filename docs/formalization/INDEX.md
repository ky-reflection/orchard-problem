# Lean theorem and verification index

[Mathematical guide](STABILITY.md) · [Reproduction](../REPRODUCIBILITY.md) · [Public imports](../../research/translation.lean) · [Chinese research notes](../../research/translation/README.md)

For distinct real plane points, $D=\binom n2-3t_3$. The distance $\delta_H$ counts both sides of the symmetric difference after projective normalization. The weight $w$ counts missing sites once and exterior sites twice. In every critical-scale row, $\lambda$ is a **fixed positive** limit of $2D/n^{3/2}$ or, for prescribed weights, of $w/\sqrt n$. Universal recovery means one function works eventually along every sequence at that scale. Its starting index can depend on the sequence.

Each link below goes to a Lean declaration. The notation shortens namespace prefixes as follows.

| Prefix | Lean namespace |
| --- | --- |
| O | `Orchard` |
| U | `OrchardAudit86` |
| R | `Orchard.RealRows.Rigidity` |
| S | `Orchard.RealRows.Second` |
| C | `Orchard.RealRows.TheoremC` |
| Q | `Orchard.RealRows.TheoremC.Spectrum` |
| B | `Orchard.RealRows.TheoremC.Spectrum.Band` |
| X | `Orchard.RealRows.TheoremC.Spectrum.Collision` |

### How to audit a row

Every row below has the same audited transitive axiom set, `propext`, `Classical.choice` and `Quot.sound`. The [consumer](../../scripts/verify_theorem_c.py) checks each name in a new Lean process. The [replay](../../scripts/replay_theorem_c.lean) checks declarations in the local closure with only external imports in the starting environment. The [classical verifier](../../scripts/verify_real.py) additionally audits the Orchard entry. The release includes the per-name reports. The source links and hypotheses are essential because axiom lists alone do not reveal explicit premises.

For example, to inspect the sharp profile threshold, import the public root and print both the proposition and its assumptions.

~~~lean
import research.translation
open Orchard.RealRows.TheoremC.Spectrum.Collision
#print ReadsProfile
#check @profile_threshold
#print axioms profile_threshold
~~~

## Subquadratic stability

| Lean declaration | Verified statement |
| --- | --- |
| [U.stability](../../research/phase86/Stability.lean#L45) | Absolute $N,K$ with $K>0$ suffice for recovery whenever $n\ge N$ and $KD\le n^2$. |
| [U.subquadratic](../../research/phase86/Stability.lean#L85) | The established recovery conclusion holds eventually if $n\to\infty$ and $D=o(n^2)$. |
| [U.canonical](../../research/phase86/Raw.lean#L16) | Finite affine theorem with exact triple count, real ceiling and uniqueness of the normalized parent. |
| [U.raw_subquadratic](../../research/phase86/Raw.lean#L34) | Affine sequence theorem with a unique parent within $1254\max(1,\lceil D/n\rceil)$ edits. |
| [U.projective_stability](../../research/phase86/Projective.lean#L12) | Uniform recovery and uniqueness for normalized projective input. |
| [U.projective_subquadratic](../../research/phase86/Projective.lean#L36) | Projective sequence theorem using the determinant definition of exact triple lines. |

## Classical orchard problem

| Lean declaration | Verified statement |
| --- | --- |
| [O.upper_from_875](../../Orchard/ReverseUpper.lean#L31) | Upper bound from 875. |
| [O.maximum_from_875](../../Orchard/ReverseUpper.lean#L49) | Exact maximum including attainment for $n\ge875$. |
| [O.Nineteen.threshold_lower](../../Orchard/NineteenResult.lean#L64) | The 19-point obstruction forces any continuous threshold to be at least 20. |
| [O.least_le_875](../../Orchard/ReverseUpper.lean#L52) | The least such threshold is at most 875. |
| [R.classification](../../research/translation/StrongOrchard.lean#L52) | For $n\ge1800$, $D\le n$ iff the configuration is complete. |
| [R.complete_coset](../../research/translation/StrongOrchard.lean#L59) | Exhibits an actual finite subgroup and translate. |
| [S.complete_spectrum](../../research/translation/SecondSpectrum.lean#L84) | Exact possible defects at $D\le n$, for $n\ge1800$. |
| [S.second_upper](../../research/translation/SecondUpper.lean#L89) | Upper bound and equivalence to the optimal deletion condition for $n\ge50000$. |
| [S.noncomplete_maximum](../../research/translation/SecondExamples.lean#L143) | The second extremum is attained. Its equality cases are exactly the optimal deletions. |
| [S.defect_spectrum](../../research/translation/SpectrumResults.lean#L12) | Exact spectrum through $2D\le3n$, for $n\ge50000$. |
| [S.unique_hole](../../research/translation/SpectrumResults.lean#L63) | Unique missing projective point when $n<D\le3n/2$, for $n\ge50000$. |

## Geometric stability

| Lean declaration | Verified statement |
| --- | --- |
| [C.exact_lines](../../research/translation/CanonicalSemantics.lean#L39) | Exact triple lines are real affine lines with three incident sites. |
| [C.raw_defect](../../research/translation/CanonicalSemantics.lean#L45) | The subtraction defining $D$ is nonnegative and twice $D$ counts the failed ordered pairs. |
| [C.real_exponent](../../research/translation/CSemantics.lean#L14) | Equivalence of $D^{10000}\le n^{15001}$ and $D\le n^{1.5001}$. |
| [C.real_ceiling](../../research/translation/CSemantics.lean#L23) | The natural budget equals $b=\max(1,\lceil D/n\rceil)$ for positive $n$. |
| [C.theorem_C](../../research/translation/PComplete.lean#L26) | Unconditional internal statement with integer powers. |
| [C.real_C](../../research/translation/CSemantics.lean#L83) | Real-exponent statement with a closed finite translate and at most $1254b$ edits. |
| [C.real_C_plus](../../research/translation/CanonicalSemantics.lean#L94) | Unique parent within budget and the reverse bound for all competitors. |
| [C.real_edit_bound](../../research/translation/CanonicalSemantics.lean#L61) | $D\le n+2n\delta$ for every complete parent, at every size. |
| [C.canonical_distance](../../research/translation/CanonicalSemantics.lean#L114) | Unique nearest parent and $(1+D/n)/2\le 1+\delta_{\min}\le1255(1+D/n)$. |
| [C.third_radius](../../research/translation/SharpRecovery.lean#L38) | Uniqueness in the open edit ball of radius $n/3$ for $n\ge27$. |
| [C.half_separation](../../research/translation/SharpRecovery.lean#L43) | If $3\delta_H\le n$ and $K\ne H$, then $n\le\delta_H+2\delta_K$. |
| [C.sharp_canonical](../../research/translation/SharpRecovery.lean#L57) | Every competing parent has $\delta_K\ge n/2-627b$ in the eventual stability range. |
| [C.Nested.sharp_examples](../../research/translation/NestedCosets.lean#L103) | Arbitrarily large real nested configurations attain both radius and separation boundaries. |

## Defect quantization

| Lean declaration | Verified statement |
| --- | --- |
| [Q.retained_identity](../../research/translation/QuantizedEdits.lean#L98) | Exact balance with missing pairs, tangents, flexes, gains and losses. |
| [O.ZeroCount.grid_power](../../research/translation/PencilPower.lean#L94) | Uniform $36$th-power bound for marked secants of a nonempty closed grid. |
| [Q.ray_power](../../research/translation/Subcritical.lean#L11) | Every external affine centre satisfies $k^{36}\le C M^{17}$ uniformly in the projective parent of size $M$. |
| [Q.critical_incidence](../../research/translation/Subcritical.lean#L58) | The incidence sum is $o(M)$ even with $O(\sqrt M)$ exterior points. |
| [Q.subcritical](../../research/translation/Subcritical.lean#L96) | For $D=o(n^{3/2})$, $2D/n-w-2\to0$ and $w=\operatorname{round}(2D/n)-2$ eventually. |
| [Q.critical](../../research/translation/CriticalScale.lean#L58) | Arbitrarily large pure deletions at order $n^{3/2}$ can stay away from every integer in the coordinate $2D/n$. |
| [B.critical_band](../../research/translation/CriticalBand.lean#L31) | Eventual nonemptiness and Hausdorff convergence of the normalized band to $[0,1]$. |
| [B.track](../../research/translation/CriticalBand.lean#L52) | Approximation for any moving target with prescribed sizes and eventual weights. |
| [B.weight_limit](../../research/translation/BandInverse.lean#L77) | At positive critical scale $w/\sqrt n\to\lambda$. |
| [B.offset_spectrum](../../research/translation/CriticalSpectrum.lean#L27) | All attainable offset limits form $[-\lambda^2,0]$, even with prescribed sizes. |
| [B.adjacent_iff](../../research/translation/CriticalSpectrum.lean#L54) | Asymptotic contact between prescribed adjacent weight bands iff $\lambda\ge1$. |
| [B.ordinary_readout](../../research/translation/BandReadout.lean#L99) | Plain rounding is universally eventually correct iff $\lambda^2<1/2$. |
| [B.centered_readout](../../research/translation/BandReadout.lean#L102) | Adding $2D^2/n^3$ before rounding succeeds universally iff $\lambda<1$. |
| [B.continuous_readout](../../research/translation/BandReadout.lean#L108) | Sharpness among continuous additive corrections. |

## Exact integer collisions and line multiplicities

| Lean declaration | Verified statement |
| --- | --- |
| [X.exact_pair](../../research/translation/CollisionPair.lean#L79) | For $w=6k$, $k\ge3$, $n=w(w+1)$, two pure deletions have equal $n,t_3$ and weights $w,w+1$. |
| [X.collisions](../../research/translation/CollisionLimit.lean#L55) | Two pure-deletion sequences with identical integer observations and $D/n^{3/2}\to1/2$. |
| [X.always_wrong](../../research/translation/CollisionDecoder.lean#L46) | At $\lambda=1$ an arbitrary two-count decoder can fail at every index on pure deletions. |
| [X.all_scales](../../research/translation/ExactCollision.lean#L100) | Exact two-count collisions at each fixed $\lambda\ge1$. |
| [X.decoder_threshold](../../research/translation/ExactCollision.lean#L132) | Some function of $n,t_3$ works universally iff $\lambda<1$. |
| [X.extend_preserving](../../research/translation/CollisionExtend.lean#L49) | Exterior insertion can preserve both the triple count and the set of high lines. |
| [X.ordinary_count](../../research/translation/MultiplicityCollision.lean#L31) | Without high lines, $t_2+3t_3=\binom n2$. |
| [X.example_342](../../research/translation/MultiplicityCollision.lean#L123) | 342 sites, 3,393 ordinary lines, 18,306 triple lines, weights 18 and 19. |
| [X.profile_pairs](../../research/translation/MultiplicityCollision.lean#L61) | Equal counts at every multiplicity, no four collinear sites, adjacent weights at every index. |
| [X.profile_failure](../../research/translation/MultiplicityCollision.lean#L86) | Each profile decoder can fail at every index for any fixed $\lambda\ge1$. |
| [X.profile_threshold](../../research/translation/MultiplicityCollision.lean#L111) | Some function of $n$ and all $t_k$ for $k\ge2$ works universally iff $\lambda<1$. |

## Proof dependencies

The [Lake targets](../../lakefile.toml) include `Orchard`, `OrchardExtensions`, `OrchardSpectrum` and `OrchardStability`. The [stability guide](../../research/phase86/README.md) traces the proof from real strips to projective transport. Use [the import graph exporter](../../scripts/release_audit.py) to obtain the full module graph, including shared dependencies. An import edge records availability of a module. It need not indicate that a particular theorem uses every declaration in that module.

| Conclusion | Inputs and main proof steps |
| --- | --- |
| Classical maximum | [Real lines](../../Orchard/Lines.lean) and [pair partition](../../Orchard/Budget.lean), [cyclic lower bound](../../Orchard/Lower.lean), [reverse counting](REVERSE.md), [maximum](../../Orchard/ReverseUpper.lean). |
| Classification and second extremum | [Group model](../../Orchard/GroupModel.lean), [coset rigidity](../../research/translation/CosetRigidity.lean), [classification](../../research/translation/StrongOrchard.lean), [deletion count](../../research/translation/SecondCount.lean), [real subgroups](../../research/translation/RealSubgroups.lean) and the upper and attainment results above. |
| Canonical geometry | [Incidence, conic, grid and pencil steps](STABILITY.md#proof-map) imply Theorem C. [Model uniqueness](../../research/translation/CanonicalModel.lean), [reverse estimate](../../research/translation/EditDefect.lean) and [nested examples](../../research/translation/NestedCosets.lean) give the sharp recovery statements. |
| Projection bound | [Projection primitives](../../research/translation/ProjectionMesh.lean), [symmetric descent](../../research/translation/RootOrbit.lean), [weighted Rolle steps](../../research/translation/RolleTower.lean), [interior bounds](../../research/translation/InteriorBudget.lean), [finite scales](../../research/translation/FiniteScales.lean), [cubic determinant](../../research/translation/AuxiliaryCubic.lean) and [interval rigidity](../../research/translation/ArcPatch.lean) give the marked direction bound. |
| Quantization | Canonical geometry, [edit balance](../../research/translation/QuantizedEdits.lean), [loss reduction](../../research/translation/QuantizationLimit.lean) and the projection bound give the subcritical result. [Pure deletion examples](../../research/translation/CriticalHoles.lean) supply the critical obstruction. |
| Critical interval | [Finite window](../../research/translation/BandFinite.lean), [residue class construction](../../research/translation/BandHoles.lean), [integer product adjustment](../../research/translation/BandProduct.lean) and [compact cover](../../research/translation/BandCover.lean) yield the Hausdorff limit. [Inverse estimate](../../research/translation/BandInverse.lean) converts sizes and weights to observed defects. |
| Sharp decoding | The interval gives the quadratic correction. [Kernel holes](../../research/translation/CollisionKernel.lean) and [punctured holes](../../research/translation/CollisionRows.lean) are [placed in one affine chart](../../research/translation/CollisionChart.lean). [Safe insertions](../../research/translation/CollisionExtend.lean) and [cubic line sections](../../Orchard/CubicLine.lean) preserve the multiplicity obstruction. |

## Scope

The 875 theorem is unconditional in its size range. The classification and second extremum have their own explicit starting sizes. Theorem C is eventual and does not provide a practical numerical starting size. The threshold for recovering a weight from counts concerns fixed limiting scales. It does not assert that the labelled incidence structure, coordinates or every individual size admit ambiguity.

[Conditional smaller thresholds](../../research/triples/README.md), [historical derivations](../derivations.tex) and [proposed refinements](../../research/translation/PAPER_MAP.md) retain their separate proof status. AI systems including OpenAI Codex contributed substantially to exploration, formal proofs and verification. Formal checking does not establish novelty, peer review or correctness of unformalized drafts.
