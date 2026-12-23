# Phase 7 starting lemmas

These results build with `lake build OrchardSpectrum`. The published Theorem C retains its original hypothesis. The statements below do not establish a larger stability range.

For a focused check independent of later spectrum modules, run

```sh
lake build research.translation.GridOverlap research.translation.Phase7Recovery research.translation.Phase7PencilBridge research.translation.Phase7Semantics
lake env lean scripts/check_phase7.lean
```

The [downstream check](../../scripts/check_phase7.lean) restates the grid hypothesis with affine quotients, relates the direct neighbour count to the library definition, and reports the axioms of the results used here.

## Reduction to a cubic trace

In [Phase7Recovery.lean](Phase7Recovery.lean), write $n=|S|$ and $b=\max(1,\lceil D/n\rceil)$. For $n\ge 30000b$, `conclusion_iff_seed` proves the equivalence of

* existence of a closed parent at projective edit distance at most $1254b$,
* existence of a full cubic without a line component containing at least $102b$ original points.

Indeed, with $s$ on the cubic and $r=n-s$ outside, [exterior_product](../../Orchard/CoarseTail.lean) and the [charge budget](TheoremCTail.lean) give $8sr\le810bn$. If both counts are at least $102b$, their product is at least $102b(n-102b)$, a contradiction. Thus $r<102b$ and the existing half-support recovery applies. In the reverse direction, [retained_smooth](CanonicalModel.lean) counts only the affine originals retained in the projective parent. Points at infinity need no special position assumption.

For $n\to\infty$ and $D/n^2\to0$, `eventual_reduction` gives the equivalence eventually. Proving that a seed always exists in this range remains open here.

## Two finite tools

[Phase7Grid.lean](Phase7Grid.lean) provides the following results.

* `Grid.extract_cubic` finds an edge $uv$ of any nonempty bipartite graph on $A,B$ with $Z$ edges such that $Z^3\le |A|^2|B|^2 e(N(v),N(u))$. Both Cauchy–Schwarz steps count repeated vertices. The bound does not imply a simple four-cycle. [APcover](PCrossing.lean) and `APcover.rectangular_lattice` turn the estimate into a projective lattice on a subset of the actual overlap, assuming the points avoid the line joining the two centres.
* For a family $F_i$ of subsets of an $n$-element set, put $m_i=|F_i|$, $M=\sum_i m_i$, $Q=\sum_i m_i^2$. Assume $Kn|F_i\cap F_j|\le m_i m_j$ for distinct indices. Then `Grid.second_moment` gives $K M^2+Q\le KnM+M^2$. For $K=3$ and $Q+d\ge n^2$, `Grid.strong_member` gives $n(n-\max_i m_i)\le 2d$ for a nonempty family. In particular, a **fixed** overlap factor $1/3$ suffices when $d=o(n^2)$. Coverage of all but $d$ ordered pairs implies the required bound on $Q$. Coverage of points alone is insufficient.

The bound also allows exceptional ordered pairs. With

$$
E=\sum_{i\ne j}\max(0,3n|F_i\cap F_j|-m_i m_j),
$$

`Grid.strong_member_excess` proves $n(n-\max_i m_i)\le 2d+E$. The code uses natural subtraction for the positive part. The earlier pointwise version follows by setting $E=0$.

## Low-degree points in projective grids

Let $S$ be the original affine set. Write $d_S(p)$ for its defect degree at $p$. A [lattice witness](TheoremC.lean) places at least $M$ members of $U\subseteq S$ in $\{0,\ldots,K-1\}^2$ after a nonsingular projective change of coordinates. Only the selected originals need nonzero denominators. No assumption is made about filling the grid.

[GridBound.lean](GridBound.lean) proves the following finite estimates.

* `Lattice.degree_sum` selects exactly $M$ witnesses $V\subseteq U$ with $M^3\le1536K^2(M+\sum_{p\in V}d_S(p))$. The same bound using the sum over all of $U$ is `Lattice.total_defect`.
* If $d_S(p)\le\Delta$ throughout $U$, `Lattice.low_defect` gives $M^2\le1536K^2(\Delta+1)$. The real version `Lattice.sqrt_bound` gives $M\le48K(1+\sqrt{\Delta})$.

The proof has three ingredients.

1. [PrimitiveDirections.lean](PrimitiveDirections.lean) counts positive coprime pairs in $[1,R]^2$ using a finite union bound and a telescoping inequality for integer quotients. At least $R^2/4$ pairs survive.
2. [GridProjective.lean](GridProjective.lean) uses the integer label $bi-aj$. Its range has size at most $2KR+1$. The signed area identity sends collinear triples back to the original plane. Injectivity and coprimality give at most one direction per ordered pair of distinct points.
3. [GridHeavy.lean](GridHeavy.lean) charges three distinct neighbours to each point on a fibre of size at least four. Above $M\ge32K$ take $R=\lfloor M/(16K)\rfloor$. Then $6(2KR+1)\le M$, $R\ge2$ and $M\le24KR$. The charge $3MR^2\le8\sum_{p\in V}d_S(p)$ yields the constant $24^2\cdot 8/3=1536$. Empty witnesses and smaller sets are handled separately.

## Overlap with separate covering budgets

[PCover.lean](PCover.lean) proves `ap_active` by packing inside the active set itself. The ambient configuration still determines each step. In particular the budget for $m$ segments is $mt\le|\mathrm{active}|$. For a chosen subset $X$, `ap_local` requires $t$ close neighbours in $X$ at each point, counting the point itself. Filtering an active set does not automatically preserve that property.

[GridOverlap.lean](GridOverlap.lean) combines the rectangular extraction with the grid bound. For distinct normalized centres and their pole charts, take active sets of sizes $m,m'$ at scale $t>0$. For any subset $U$ of their intersection with $d_S\le\Delta$, `Pencil.active_overlap` proves

$$
\big(t\max(0,|U|-J)\big)^6\le38400(mm')^4(\Delta+1)
$$

whenever $J\ge4$ and $J^2\ge4D(S)$. The [join estimate](PCut.lean) pays for points on the line of centres. The other points are covered by progressions of length $4t+1\le5t$. Their grid bound contributes the factor $1536\cdot5^2$. The more general `Pencil.with_join` accepts any two covers meeting these individual segment budgets.

The estimate alone does not produce a family with near-total pair coverage and small total excess. A large pencil also does not supply a cubic trace by itself.

## Scale check

The following asymptotic calculation is separate from the Lean results. For the low-degree overlap above, taking $J=\max(4,\lceil2\sqrt D\rceil)$ gives an upper bound by a uniform constant times

$$
1+\sqrt D+(mm')^{2/3}(1+\Delta)^{1/6}/t.
$$

Relative to $mm'/n$, the two costs for $D=n^\alpha$ at the limiting powers $t=n^{2-\alpha}$, $L=n^{4-2\alpha}$ and $\Delta=n^{\alpha-1}$ have exponents $9\alpha/2-7$ and $5\alpha/2-23/6$ for $\alpha\ge 1$. The latter vanishes at $23/15$, where the former is $-1/10$.

For $D=o(n^{23/15})$ one can use

$$
t=\lceil n^{7/15}\rceil,\qquad L=\lceil n^{14/15}\rceil,\qquad
\Delta=\left\lceil\sqrt{(1+D/n)n^{8/15}}\right\rceil.
$$

Then $\Delta=o(n^{8/15})$ and $D/(n\Delta)=o(1)$, including $D=0$. Both relative costs tend to zero, as do $t(D+n)/n^2$ and $LD/(tn^2)$. Applying this calculation to a family of pencils requires control of the discarded points and pairs, together with local supply for any restricted pools used in the budgets. The scale calculation alone yields no new exponent for Theorem C.

Gemini Neon supplied independent calculations and drafted Lean proofs for primitive directions, fibre counting and the projective chart. Codex revised and integrated those proofs, developed the remaining bounds and ran the Lean checks.

## Phase 7.1B: good-point filtering, non-concurrent triangles and dominant pencil bridge

Phase 7.1B closes the remaining combinatorial-geometry steps inside the pencil branch at the $23/15$ endpoint, leaving only the Phase 7.2 nonlinear short-arc incidence and small-conics hypotheses. All published Theorem C statements and Phase 5 modules remain untouched.

### Good-point filtering and self-supplying filtered active sets

* [Phase7BadDegree.lean](Phase7BadDegree.lean) proves `sum_defectDegree` ($\sum_{p\in S} d_S(p)=2D$), `badSet_card_bound` ($(\Delta+1)|\mathrm{Bad}_\Delta|\le 2D$), and `badPoint_pair_budget`.
* [Phase7WindowCount.lean](Phase7WindowCount.lean) proves pure finite window double-counting on intervals via contiguous $t$-blocks plus one end-aligned tail block (`blockStarts_cover`, `blockStarts_mult_le` with multiplicity $\le 2$, and `badIndices_card_le` with exact cancellation of $t$), together with `family_inter_sum_le`, `bad_window_count`, and symmetric triple-pruning (`pruneTriple_linear`, `pruneTriple_uncovered`).
* [Phase7Supply.lean](Phase7Supply.lean) defines `GoodWindow`, `GoodLive` and `goodActive S t Δ g`. Because every low-defect point in a good $t$-window inherits the same `GoodLive` witness, `goodActive` is **self-supplying** with no two-tier pool mismatch: `goodActive_neighbours_two` gives $t\le 2|(\mathrm{goodActive}\cap\mathrm{close})|$. Moreover, `upright_reaches` and `goodActive_subset_reach` prove $\mathrm{goodActive}(O)\subseteq\mathrm{reach}(O)$ unconditionally (without requiring a 5-point pivot axis), yielding `goodActive_sum_bound`: $t\sum_{O\in M}|\mathrm{goodActive}(O)|\le 16D$.
* [Phase7FilteredCover.lean](Phase7FilteredCover.lean) proves `ap_goodActive`: $mt\le 2|\mathrm{goodActive}(O)|$ with an `APcover` of length $4t+1$.
* [Phase7FilteredOverlap.lean](Phase7FilteredOverlap.lean) proves `goodActive_overlap` with constant $38400\cdot 2^8=9830400$, its pure-$\mathbb{N}$ separation corollary `goodActive_sep` (showing $3n|F_O\cap F_P|\le|F_O||F_P|$), and the real corollary `goodActive_overlap_real` with constant $15$.
* [Phase7Filter.lean](Phase7Filter.lean) resolves the fact that `Input S c` does not expose disjointness of `c.system.strips p` without editing `Orchard/`: using max-degree-2 adjacency from `hc.spans` and `hc.witnessed`, `minimal_path_subcover` extracts a covering subfamily of pointwise multiplicity $\le 2$. Combining this with `badIndices_card_le` and `badSet_card_bound` yields `goodMiss_bound` and `goodClean_loss`:
  $$(\Delta+1)\,\mathrm{uncovered}(S,\mathrm{GoodClean})\le 540t(\Delta+1)D+108nD+6(\Delta+1)\,\mathrm{mass}(S,S,\mathrm{RichPairAt}(t+3,B)).$$

### Non-concurrent weighted triangles

* [TriangleWeights.lean](TriangleWeights.lean) proves in pure $\mathbb{N}$ (without $\mathbb{R}$ or square roots) `weighted_triangle_sq`, `weighted_triangle_threshold` ($t^2(\sum N_{ijk})^2\le(\sum w_{ij}^2)^3$), and bounded-multiplicity line-square bounds (`bounded_mult_sq_sum`).
* [TriangleCharge.lean](TriangleCharge.lean) proves `pair_map_triangle_bound`, `pair_map_triangle_bound_of_sq_sum`, and the bonus $8/5$ global join-line Cauchy–Schwarz lemma `join_line_global_cs`.
* [TriangleGeometry.lean](TriangleGeometry.lean) handles collinear centers and ideal points uniformly via `pairPool S O P` (points on the unique axis through $O\ne P$ starting an arc with `Ticket` for both $O$ and $P$). By `arc_bound` and `tickets`, each point on an axis pays at most $4$ ordered pairs $(O,P)$, giving `pairPool_sq_sum`: $\sum_{O,P}|\mathrm{pairPool}(O,P)|^2\le 10D$. Backward tickets (`Walk.ticket_rev`, `Walk.marks_both`) cover all run indices for $t\ge 3$ ($d.m\ge 6$) with zero endpoint loss. Parameterizing run length by `CoordinatedAt S (t+3)` decouples Phase 7.1B from the old `Long` threshold. As a bonus for future exponents, `active_join_sum_sq_le` establishes the $8/5$-grade global $OP$-line bound with constant $180$.
* [TriangleLoss.lean](TriangleLoss.lean) combines these to prove `nonconcurrent_mass_bound_at` ($t^2 N_{\mathrm{nc}}^2\le 1000 D^3$) and `concurrent_pruning_at` (with factor-1 uncovered loss, avoiding any vertex deletion).

### Dominant pencil bridge and $23/15$ conditional closure

* [Phase7Dominant.lean](Phase7Dominant.lean) strengthens `Grid.strong_member_excess` to `Grid.strong_member_rest`:
  $$n\sum_{j\ne i_{\max}} m_j\le 3d+2E,\qquad \sum_{j\ne i_{\max}} m_j^2\le 3d+2E.$$
  Without requiring disjoint colour sets, `Pencil.dominant_pencil_extract` and `Pencil.dominant_pencil_contradiction` pass directly through `Live.vertical`, `vertical_vectors`, and `vector_gap` to give $n^2 < 50000(4\,\mathrm{uncovered}(S,T)+3n+2E)$.
* [Phase7Budgets.lean](Phase7Budgets.lean) proves `overlap_zero_excess`, the parametric `phase7_finite_budget`, and the concrete endpoint theorem `phase7_endpoint_actual` instantiated with the verified Lean constants ($N_{\mathrm{actual}}=300^{15}$, $C_{\varepsilon,\mathrm{actual}}=10\cdot 1200000000^{15}$, $t=3s^7$, $L=225s^{14}$, $\Delta=s^8$, $J=s^{12}$ for $s=\lfloor n^{1/15}\rfloor$).
* [Phase7PencilBridge.lean](Phase7PencilBridge.lean) assembles the entire Phase 7.1B chain into `phase7_goodCoordinated_obstruction`, `phase7_goodClean_obstruction`, `phase7_endpoint_pencil_closure`, and `phase7_endpoint_conditional_recovery`: for $n\ge N_{\mathrm{actual}}$ and $C_{\varepsilon,\mathrm{actual}} D^{15}\le n^{23}$, there exists $t\ge 3$ with $n^7\le t^{15}\le 3^{15}n^7$ such that `SmallConics S` together with $6000000\,\mathrm{mass}(S,S,\mathrm{RichPairAt}(t+3,203b))\le n^2$ implies full parent-coset recovery `Conclusion S`.

## Phase 7.2A: unconditional $23/15$ quantitative stability (Theorem $D_0$)

Phase 7.2A discharges both remaining nonlinear hypotheses unconditionally via nine-dimensional evaluation vectors and a parameterized finite sweep (detailed in [NINE_SWEEP.md](NINE_SWEEP.md)), without modifying the published Theorem C statement or Phase 5 modules.

* **Local nine-tuple incidence** ([EvalCubic.lean](EvalCubic.lean), [EvalCubicBezout.lean](EvalCubicBezout.lean), [EvalNine.lean](EvalNine.lean), [EvalQuad.lean](EvalQuad.lean), [EvalLocalIncidence.lean](EvalLocalIncidence.lean)): proves generalized cubic Bézout (`common_zeros_le_nine`, covering reducible and affine-degree-$<3$ forms), Scheme A per-incidence $9$-tuple injection for cubics, $5$-tuple injection for line-free quads, and the combined local block bound `block_bound_nine_two_subset` ($\sum_{X\in V}|X\cap B|\le 9|V|+2|B|^9$).
* **Parameterized finite sweep** ([SweepBlocks.lean](SweepBlocks.lean), [SweepMovement.lean](SweepMovement.lean), [SweepIncidence.lean](SweepIncidence.lean), [SweepRichSupports.lean](SweepRichSupports.lean), [SweepPairMass.lean](SweepPairMass.lean)): generalizes the real-branch sweep to free parameters $(h,g)$ with per-track tag budgets and sharp fiber volume, proving $m r^{17}\le 2C_1^{\mathrm{base}} n^9 + 2C_2^{\mathrm{base}} n r^{16}$ and the zero-log dyadic pair-mass bound `pair_mass_bound_two`.
* **Conics, traces, and non-circular scale budgets** ([Phase7Conics.lean](Phase7Conics.lean), [Phase7Traces.lean](Phase7Traces.lean), [Phase7Scale.lean](Phase7Scale.lean)): decouples `SmallConics S` from `InRange S` via `Chords.exclude`, proves `pair_union_at`, `support_large_card_le`, `dyadic_pair_sum_bound`, and generalizes Phase 7.1B endpoint budgets to arbitrary $t=As^7$ (`phase7_endpoint_for_scale`, `rich_mass_le_of_tail`).
* **Unconditional Theorem $D_0$ and consumer semantics** ([Phase7Endpoint.lean](Phase7Endpoint.lean), [Phase7Complete.lean](Phase7Complete.lean), [Phase7Semantics.lean](Phase7Semantics.lean)):
  * `theorem_D0`: $\exists C, N > 0,\;\forall S,\; N\le |S| \to C\,D(S)^{15}\le |S|^{23}\to\mathrm{Conclusion}(S)$ (explicitly at $N_{D_0}=300^{15}$, $C_{D_0}=10 M^{15}$).
  * `theorem_D0_little_o` ($D=o(n^{23/15})$), `theorem_D0_fixed_alpha` ($\forall\alpha<23/15$), and `theorem_D0_exp_153` ($D^{100}\le n^{153}$), strictly surpassing Theorem C's $1.5001$ threshold.
  * `theorem_D0_canonical_unique`, `theorem_D0_unique_nearest`, `theorem_D0_two_sided_edit`, and raw `Finset (ℝ × ℝ)` real-number semantics (`theorem_D0_raw_real`, `theorem_D0_raw_little_o`, `theorem_D0_raw_fixed_alpha`).
