# Subquadratic Stability and Defect Quantization for the Real Orchard Problem

For a finite set $S$ of $n$ distinct real plane points, let $t_k$ count lines
containing **exactly** $k$ of the points. The defect $D=\binom n2-3t_3$ counts
pairs whose joining line fails to have size three.

**Subquadratic stability.** If $n\to\infty$ and $D=o(n^2)$, eventually there is
exactly one complete coset $B$ on a real projective cubic satisfying

$$
|S\triangle B|\le 1254\max(1,\lceil D/n\rceil).
$$

Here a complete coset is a translate of a finite subgroup of the smooth
points, closed under third intersection. The cubic has no line component.
The result covers real affine and projective configurations, including
points at infinity. No bound on the number of points on any one line is
required. The finite theorem gives absolute $N,K>0$ for which $n\ge N$
and $KD\le n^2$ suffice.

[Proof guide](research/phase86/README.md) · [Projective theorem](research/phase86/Projective.lean#L36) · [Independent statement checks](scripts/check_phase86.lean)

**What can the counts recover?** Give each missing site weight one and each
exterior point weight two. At any fixed positive limit $2D/n^{3/2}\to\lambda$, the counts
$n,t_3$ recover this weight eventually on every sequence exactly when
$\lambda<1$. Even the entire line multiplicity distribution cannot extend
that range.

[Mathematical guide](docs/formalization/STABILITY.md) · [Lean theorem index](docs/formalization/INDEX.md) · [Reproduce the proofs](docs/REPRODUCIBILITY.md) · [中文研究导航](research/translation/README.md)

## Results and verification

| Result | Precise scope | Lean entry |
| --- | --- | --- |
| Orchard maximum | $\lfloor n(n-3)/6\rfloor+1$ for $n\ge875$. The least threshold lies in $[20,875]$. | [Maximum](Orchard/ReverseUpper.lean#L49) · [19 points](Orchard/NineteenResult.lean#L64) |
| Complete configurations | For $n\ge1800$, $D\le n$ exactly characterizes complete closed cosets. | [Classification](research/translation/StrongOrchard.lean#L52) |
| Second extremum | Maximum and equality cases outside complete cosets for $n\ge50000$. | [Sharp maximum](research/translation/SecondExamples.lean#L143) |
| Subquadratic stability | $D=o(n^2)$, with a unique normalized parent within the edit bound. | [Affine](research/phase86/Raw.lean#L34) · [Projective](research/phase86/Projective.lean#L36) |
| Earlier canonical bound | $D\le n^{1.5001}$ for sufficiently large $n$. The edit budget is $1254\max(1,\lceil D/n\rceil)$. | [Theorem C](research/translation/CSemantics.lean#L83) · [Nearest coset](research/translation/CanonicalSemantics.lean#L114) |
| Sharp separation | Open recovery radius $n/3$ and asymptotic competitor separation $n/2$. | [Bounds](research/translation/SharpRecovery.lean#L38) · [Sharp examples](research/translation/NestedCosets.lean#L103) |
| Defect quantization | For $D=o(n^{3/2})$, $2D/n-w-2\to0$ and the weight is eventually recovered by rounding. | [Quantization](research/translation/Subcritical.lean#L96) |
| Critical band | For prescribed $w/\sqrt n\to\lambda>0$, the normalized spectrum converges to $[0,1]$. | [Hausdorff limit](research/translation/CriticalBand.lean#L31) |
| Sharp reconstruction | Universal eventual recovery exactly for $\lambda<1$, even with all $t_k$ for $k\ge2$. | [Two counts](research/translation/ExactCollision.lean#L132) · [All counts](research/translation/MultiplicityCollision.lean#L111) |

### Two configurations with identical counts

| Observation | Configuration A | Configuration B |
| --- | ---: | ---: |
| Points | 342 | 342 |
| Ordinary lines | 3,393 | 3,393 |
| Exact triple lines | **18,306** | **18,306** |
| Lines with four or more sites | 0 | 0 |
| Canonical weight | **18** | **19** |

Both configurations are pure deletions in a common real affine chart.
[The finite example](research/translation/MultiplicityCollision.lean#L123) starts
an infinite family. The obstruction applies to every function of the counts,
regardless of computability. A decoder given the point coordinates has more information.

### Verify from a fresh checkout

With Git, elan and Python 3.12 or newer installed, run the following commands.
The checkout pins Lean 4.36.0 and the Mathlib revision. The first build can take
considerable time and disk space.

~~~sh
git clone --branch v1.1.0 --single-branch https://github.com/ky-reflection/orchard-problem.git
cd orchard-problem
lake exe cache get
lake build Orchard OrchardExtensions OrchardSpectrum OrchardStability
python -B scripts/audit_formalization.py
python -B scripts/verify_real.py
python -B scripts/verify_theorem_c.py
lake env lean --run scripts/replay_theorem_c.lean
~~~

The public checks allow only `propext`, `Classical.choice` and `Quot.sound`.
Replay uses the pinned Lean kernel with the external imports as its base.
[Verification details](docs/REPRODUCIBILITY.md) explain the independent consumer,
the replay exclusions and the separate historical computations.

**Research transparency.** OpenAI Codex and other AI systems contributed
substantially to mathematical exploration, proof design, Lean development,
checking and documentation. Kernel checks concern the formal statements.
This release makes no claim of external peer review or priority.

## Defect spectrum and stability

For a set of size $n$ with $T$ exact triples, put $D=\binom n2-3T$. A complete configuration is a finite coset in the smooth real point group of a cubic, closed under third intersection.

In the [stability range](docs/formalization/STABILITY.md#canonical-quantitative-stability), the complete coset within the edit bound is also the unique nearest one. The [sharp recovery radius](docs/formalization/STABILITY.md#sharp-recovery-radius-and-separation) is strictly below $n/3$ for arbitrary observations with $n\ge27$. The reverse estimate $D\le n+2n\delta$ holds at every size for the edit count $\delta$ to any complete coset.

For $n\ge 50000$, the largest $T$ among configurations that are not complete is

$$
M_{\rm nc}(n)=\frac{n^2-4n+1+2\gcd(n+1,3)+3\gcd(n+1,4)}{6}.
$$

Every maximizer in this class comes from deleting one point from a complete coset. The [equality conditions](research/translation/SecondUpper.lean) specify the flexes and tangent fibre of the deleted point. The [reconstruction theorem](research/translation/HoleUnique.lean) also applies to sparse multiple deletions. See the [research notes](research/translation/README.md) for the development from local translations and [higher bands](research/translation/SPECTRUM.md) for work still under review.

### Defect quantization

Let $n\to\infty$ and $D=o(n^{3/2})$. For the unique complete coset $B$ within
$n/3$ edits, write $w=|B\setminus S|+2|S\setminus B|$, counting points at infinity.
The [Lean theorem](research/translation/Subcritical.lean) gives

$$
\frac{2D}{n}-(w+2)\longrightarrow0,\qquad
w=\operatorname{round}(2D/n)-2\quad\text{eventually}.
$$

Thus the point count and the number of exact triple lines recover this geometric
integer. The [projection estimate](research/translation/SUBCRITICAL.md) bounds
the number of parent triple lines through any exterior centre by $O(|B|^{17/36})$,
uniformly over parents. The [critical examples](research/translation/CriticalScale.lean)
are pure deletions with $D$ of order $n^{3/2}$. They still have a unique nearby parent,
but $2D/n$ can stay a positive distance from every integer.

### The critical band and exact recovery

For any sequences $n\to\infty$ and $w/\sqrt n\to\lambda>0$, form the set of
$((w+2)n-2D)/w^2$ over all configurations with exactly $n$ points and canonical
weight $w$. These finite sets are eventually nonempty and
[converge in Hausdorff distance](research/translation/CriticalBand.lean) to $[0,1]$.

When $D/n^{3/2}\to\lambda/2$,
the [possible limits](research/translation/CriticalSpectrum.lean) of
$2D/n-w-2$ fill $[-\lambda^2,0]$. The following correction centres this interval.

$$
w=\operatorname{round}\left(\frac{2D}{n}+\frac{2D^2}{n^3}\right)-2.
$$

This rule works eventually on **every** such sequence exactly when $\lambda<1$.
Uncorrected rounding has the stricter threshold $\lambda^2<1/2$.
See the [sharpness theorem for continuous corrections](research/translation/BandReadout.lean)
and [proof guide in Chinese](research/translation/CRITICAL_BAND.md).

### Exact integer collisions

For each $k\ge3$, take $w=6k$ and $n=w(w+1)$. There are two real configurations
of size $n$ with **the same integer triple count** and canonical weights $w$ and
$w+1$. Both are pure deletions and satisfy $2D=(w+2)n-3w$.
For example, at $n=342$ both have $18{,}306$ exact triple lines, with weights 18 and 19.

These [collisions](research/translation/CollisionPair.lean) occur at the limiting
scale $\lambda=1$. Adding equally many exterior sites to each configuration
preserves the equal counts across the pair and yields collisions at any fixed
$\lambda>1$. Consequently, for each $\lambda>0$, **some** function of $(n,t_3)$
recovers the weight eventually on **every** sequence with $2D/n^{3/2}\to\lambda$
if and only if $\lambda<1$. The [decoder theorem](research/translation/ExactCollision.lean)
allows arbitrary integer-valued functions. The [full profile theorem](research/translation/MultiplicityCollision.lean#L111) supplies the same threshold for all multiplicities, with no four collinear points in the colliding examples. [Proof guide in Chinese](research/translation/EXACT_COLLISION.md)

## Formalization

**Lean proves the exact real-plane maximum for every integer `n ≥ 875`.**
[The proof](docs/formalization/REVERSE.md) compares the two directions of
each ordered pair. The [maximum theorem](Orchard/ReverseUpper.lean) has
only the size hypothesis. The [least threshold](Orchard/Threshold.lean)
lies between 20 and 875. Its exact value is open. The [first proof](docs/formalization/CONTINUOUS.md)
explains the common construction of the paths.

[Lean now proves the real lower bound](Orchard/Lower.lean) for every
positive size. A [separate real example](Orchard/NineteenResult.lean)
attains 52 lines on 19 points, proving that every continuous threshold
is at least 20. The [real proof guide](docs/formalization/REAL.md)
explains the exact line count. The [defect and edit lemmas](docs/formalization/DEFECTS.md)
prove the residue budget for every real violation. For 20-point sets
retaining at least 16 points of a projective image of the 19-point
example, Lean gives an exact maximum of 55. For arbitrary sets the
[ordinary matching argument](Orchard/KMGraphBound.lean) gives upper
bounds of 47 at 18 points and 59 at 20 points. The [odd case](Orchard/OddHalf.lean)
gives 52 to 53 at 19 points together with the construction. A set attaining 53
would have [seven to nine isolated points](Orchard/WiringSharp.lean) with
no three collinear.

The [dual arrangement proof](docs/formalization/ARRANGEMENT.md) counts real
chambers and sides, with an exact Melchior error for noncollinear sets.
The [charged path theorem](Orchard/StripCover.lean) derives the upper
bound at sizes from 1400 given the specified paths and their joint budget.
The [integer strip argument](docs/formalization/WHOLE.md) now covers this
entire range with a different allowance. The original sharper budget
remains a separate question.

There are [real upper bounds on and near a cubic](Orchard/CubicUpper.lean).
For a real cubic without a line component, let `m` count the original
smooth points on it and `k` all other originals, including a possible
singular point. The formula is an upper bound if `k = 0` and `m ≥ 17`,
or if `m ≥ 161` and `64(k + 4) ≤ 15(m − 4)`. The
[proof guide](docs/formalization/SMOOTH.md) traces the projective group,
finite losses and exterior lines. These conditions concern the chosen
cubic. [Restoring a closed coset](Orchard/RestoreUpper.lean) also proves the
upper bound for `m ≥ 70` and `m ≥ 4k + 14`, or for `70m ≥ 239k + 10200`.

At sizes 75–89 [the angular theorem](Orchard/PencilProjection.lean) uses
only the degree, absence of a line component and the specified minimum
smooth population. For instance, 61 smooth originals suffice at size 75.
At [90–323](Orchard/ArcRangeWide.lean) the condition is `m ≥ 3k + 14` for
even sizes and `m ≥ 3k + 21` for odd sizes. [From 282](Orchard/ArcRangeReal.lean)
`k ≤ 62` also suffices.

Run `python -B scripts/verify_real.py --cache`
with Lean 4.36.0 and Lake to build and inspect the declarations.

The [proof map](docs/formalization/PROOF_MAP.md) traces the proposed
maximum theorem back to its mathematical inputs. The
[current status](docs/formalization/STATUS.md), [open obligations](docs/formalization/OBLIGATIONS.md)
and [rebuild instructions](docs/formalization/AUDIT.md) distinguish
the numerical theorem, the real-plane reduction and the independent
[small-case evidence](docs/formalization/SMALL_CASES.md).

## Conditional calculations below the proved range

The [current research draft](research/triples/README.md) proposes
`t3(n) = floor(n(n-3)/6) + 1` for **n = 60 and every integer n ≥ 62**.
The [72–74 extension](research/triples/threshold-72.md) uses the flex
price, a joint bound for two cubic curves and a separate packing
estimate. Its [Python replay](research/triples/verify_72.py) checks
the numerical implications under the stated geometric hypotheses.
The [calculation at 60–71](research/triples/frontier60.md) covers
69–71 using [chord and class bounds](research/triples/middle60.md)
and [defect parity at 70](research/triples/even70.md). The
[quadrilateral argument](research/triples/corner68.md) excludes
738 triple lines at 68, giving the conditional maximum 737.
The [complete face comparisons](research/triples/faces67.md)
give conditional maxima of 694 at 66 and 715 at 67. The
[two-path and three-class bounds](research/triples/twopath65.md)
complete the calculation at 65, with conditional maximum 672.
The [exclusive pairs and exterior triples](research/triples/last64.md)
close the last case at 64, giving the conditional maximum 651.
The [separate ear prices](research/triples/rays65.md) and
[46-point selection](research/triples/selection63.md) give
the conditional maximum 631 at 63. The [pencil bounds](research/triples/pencils62.md)
and [last four populations](research/triples/finish62.md) give the
conditional maximum 610 at 62. The [individual chord prices](research/triples/lists60.md)
and [last seven populations](research/triples/last60.md) give
the conditional maximum 571 at 60. The
[replay](research/triples/verify_frontier60.py) leaves cases at
61, with [at most one extra three-point line](research/triples/euler65.md)
under the same hypotheses.

From 75 onward the [Lean 4 theorem](research/triples/orchard_75.lean) excludes the
specified numerical input for every n ≥ 75. This is a conditional
result. A real configuration violating the bound must first be shown
to supply the input. The [audit guide](research/triples/geometry-audit.md)
identifies the geometric, combinatorial and computational steps that
still need independent review. The separate
[real construction](research/triples/cubic.md) supplies the lower bound.

The [75–79 argument](research/triples/threshold-75.md) splits
350 size pairs into [293 incidence cases](research/triples/every-path-n.csv),
[16 cases using overlap on a primary curve](research/triples/path_middle.csv)
and [41 angular cases](research/triples/fibres-75.md).
A [bound on chords of an ordered segment](research/triples/segment.md)
limits how many vertices a single class can carry.
The [80–89 argument](research/triples/threshold-80.md) combines a
boundary curvature estimate with a projective obstruction at an
ordinary corner. The [per-size report](research/triples/every-curve-n.csv)
covers 697 size pairs. For the 17 largest remaining pairs a
[character on a cubic](research/triples/fibres-80.md) restricts
the two ends of an arc and the position of a common partner.
The [90–119 argument](research/triples/threshold-90.md) uses a cubic
through eight intersections to complete a missing triangular sector.
It also pairs the two ends of a boundary triangle. The [local
rules](research/triples/polyfan_80.md) and [per-size report](research/triples/every-close-n.csv)
give the new prices and checks.
The [120–179 argument](research/triples/threshold-120.md) constructs
a cubic from three adjacent regular stars. It counts the six immediate
neighbours of the retained vertices on each integral cubic. The
[local proof](research/triples/fan-stars.md) and the
[per-size audit](research/triples/every-fan-n.csv) document this step.
The [180–191 argument](research/triples/threshold-180.md) uses a graph
of shared pivots and counts adjacent triangles by sector. It also
uses the direct quarter bound for large smooth subsets.
The [192–203 argument](research/triples/threshold-192.md) combines
coverage and recognition on the same paths. It also uses adjacent
mixed triples to force a cost at the two other pivots.

The previous finite checks cover each of the 1,325 integers from 75 through
1399. The [infinite tail](research/triples/orchard_all.lean) is a
separate proof for arbitrary integers from 1400 on. The
[reproduction instructions](docs/REPRODUCIBILITY.md#conditional-threshold-of-75)
include the generation and independent recheck of the profile tables.
The [defect graph](research/triples/defect.md) and the
[affine geometry](research/triples/plane.md) have separate checks.
The earlier [574 comparison](docs/descent/README.md) and
[469 extension](docs/descent/mesh-469.md) are available as overlapping
checks. The least possible continuous threshold remains open.

Two direct bounds apply when an integral cubic has `m` smooth
originals and there are `k ≥ 1` other points. The [energy
argument](research/triples/quarter.md) works at `m ≥ 70` and
`m ≥ 4k + 14`. [Three reflections and a cyclic projection](research/triples/spectrum.md)
give a second region `70m ≥ 239k + 10200` and tests using local
defect degrees. They have [separate Lean checks](research/triples/verify_regions.py)
and do not settle the full range below 75.

## Earlier manuscript results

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

At 19 points the formula gives 51. The [Lean witness of 52](Orchard/NineteenResult.lean) suffices to certify the lower limit of 20 on a continuous threshold. The exclusion of 53 at 19 still depends on the working proof.

## Repository Layout

| Path | Role |
| --- | --- |
| [Orchard/](Orchard/) | Real geometry, cubic groups, incidence bounds and the unconditional maximum |
| [research/phase86/Projective.lean](research/phase86/Projective.lean) | Subquadratic stability and uniqueness for normalized real projective input |
| [research/translation.lean](research/translation.lean) | Public Lean entry for the OrchardSpectrum target, including Theorem C |
| [research/translation/](research/translation/) | Local translations, stability, the second extremum and the defect spectrum |
| [OrchardExtensions.lean](OrchardExtensions.lean) | Additional bounds, projective separation and the group action |
| [docs/derivations.tex](docs/derivations.tex) | Mathematical working proof and exploratory reductions |
| [docs/REPRODUCIBILITY.md](docs/REPRODUCIBILITY.md) | Verification commands, replay scope, and build steps |
| [docs/REPRODUCE.txt](docs/REPRODUCE.txt) | Historical research log with commands run from `research/` |
| [scripts/verify_theorem_c.py](scripts/verify_theorem_c.py) | Public statements, including subquadratic stability, and transitive axiom audit |
| [scripts/verify.py](scripts/verify.py) | Historical manuscript and archive checks |
| [research/triples/](research/triples/) | Conditional threshold 62, geometric derivations, Lean proofs and exact verification scripts |
| [research/triples/verify.py](research/triples/verify.py) | Finite checks, table reconstruction and reverse allocations |
| [research/orchard_descent.lean](research/orchard_descent.lean) | Lean arithmetic for the proposed 574 threshold |
| [docs/descent/](docs/descent/) | Derivations, assumptions and checks for the weighted incidence method |
| [research/orchard_threshold.lean](research/orchard_threshold.lean) | Earlier arithmetic checks including the main ranges starting at 3,426 |
| [requirements.txt](requirements.txt) | Eight pinned Python packages smoke-tested on Python 3.12 |
| [research/](research/) | Python and C++ research sources |
| [research/results/](research/results/) | Archived verdicts, tables, and DRAT certificates |

## Quick Verification

The following Python workflow concerns the earlier manuscript and archived computations. For the public Lean results use the [fresh checkout procedure](docs/REPRODUCIBILITY.md).

For the conditional calculations use the [separate verification suite](research/triples/README.md#reproduce).
The following commands run the earlier manuscript and archived small-case checks.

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
