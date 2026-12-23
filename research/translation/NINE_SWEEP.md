# Nine-Dimensional Evaluation Vectors and Parameterized Finite Sweep

This note documents the Phase 7.2A nonlinear incidence pipeline that unconditionally closes the $D=o(n^{23/15})$ stability theorem (`theorem_D0`) without planar-graph topology, crossing lemmas, or Sarkar short-arc windows.

## 1. Local nine-tuple incidence bound (`O(g^9)`)

For any finite point set $S\subset\mathbb{R}^2$ and any finite family $F$ of distinct nonlinear supports (`Support S X`, either `zeroSet S C.F` for a line-free full cubic `C` or `Q.trace S` for a line-free quad `Q`):

1. **Evaluation vectors and kernel uniqueness** ([EvalCubic.lean](EvalCubic.lean)):
   The map $p=(x,y)\mapsto v(p)=(1,x,y,x^2,xy,y^2,x^3,x^2y,xy^2,y^3)\in\mathbb{R}^{10}$ satisfies $v(p)\ne 0$ and $\langle\mathrm{formCoeffs}(G), v(p)\rangle = G.\mathrm{value}(x,y)$. Any $9$ points with linearly independent evaluation vectors force a $1$-dimensional annihilator (`finrank_ker_evalMap_eq_one`), uniquely determining the projective cubic form up to scale and hence `zeroSet S C.F` (`zeroSet_eq_of_nine_linearIndependent`).
2. **Generalized cubic Bézout** ([EvalCubicBezout.lean](EvalCubicBezout.lean)):
   For a line-free full cubic `C` and *any* nonzero cubic form `G` not proportional to `C.F` (including reducible forms, forms with line components, and forms of affine degree $<3$), `common_zeros_le_nine` bounds the common affine zeros by $9$: when `G.full` holds it applies `OrchardPlane.affine_nine`; when `¬G.full` holds it collapses `G` to `lowerQuad G` and invokes `Quad.six` ($\le 6\le 9$).
3. **Per-incidence 9-tuple injection — Scheme A** ([EvalNine.lean](EvalNine.lean)):
   For any block $B$ and cubic support $X$ with $|X\cap B|\ge 10$, every incidence $(X,p)$ ($p\in X\cap B$) extends from $u_0=p$ to a linearly independent $9$-tuple $u:\mathrm{Fin}\,9\to X\cap B$ (`exists_nine_evalVec_linearIndependent_starting_at`), since at step $j<9$ the span has dimension $\le j<9$, its annihilator has dimension $\ge 2$, and therefore contains a non-proportional form vanishing on at most $9$ points of $X$. Because $u_0$ recovers $p$ and $u$ recovers $X$, the map $(X,p)\mapsto u$ is injective, proving
   $$\sum_{X\in F_{\mathrm{cubic}}} |X\cap B| \le 9|F_{\mathrm{cubic}}| + |B|^9.$$
4. **Line-free quad 5-tuple injection** ([EvalQuad.lean](EvalQuad.lean)):
   Using `Quad.common_le_four`, any incidence $(X,p)$ with $|X\cap B|\ge 5$ extends from $u_0=p$ to $5$ distinct points in $X\cap B$, uniquely determining both $p$ and $X$. This gives $\sum_{X\in F_{\mathrm{quad}}} |X\cap B| \le 4|F_{\mathrm{quad}}| + |B|^5$.
5. **Combined local block bound** ([EvalLocalIncidence.lean](EvalLocalIncidence.lean)):
   Splitting $F$ into cubics and quads proves `block_bound_nine_two_subset`:
   $$\forall V\subseteq F,\;\forall B,\quad \sum_{X\in V}|X\cap B|\le 9|V| + 2|B|^9.$$

## 2. Parameterized finite sweep and rich-support bound

Decoupling the existing real-branch sweep from hard-coded powers of $q$ reuses the proved real algebraic geometry of [CRealGraphs.lean](CRealGraphs.lean) and [CRealBranches.lean](CRealBranches.lean) directly:

1. **Blocks and schedules** ([SweepBlocks.lean](SweepBlocks.lean)):
   `ParamSchedule.blocks_incidence` partitions $T_{\mathrm{ev}}$ sweep events into $K=\lfloor T_{\mathrm{ev}}/g\rfloor+1$ blocks of size $\le g$ (handling incomplete tail blocks cleanly) with total visitor count $\le K\cdot D_p + M_p$.
2. **Per-track tag budget and sharp fiber volume** ([SweepMovement.lean](SweepMovement.lean)):
   Building `ParamRanking` directly from `realize`, `samples`, `comparison`, `change_bound`, and `Fibre.slot` preserves the exact constants $K_{\mathrm{tr}}=3$ tracks per support, $K_{\mathrm{cr}}=66$ crossings per track pair (total variation $\le 594m^2$), and per-curve fiber multiplicity $\le 1$ (total width $\le I=\sum_{X\in F}|X|$). Replacing the uniform tag cap with a per-track `tagBound c := variation c n / h + 1` eliminates the extra factor of $m$ in `pieces.card`, yielding for every $h\ge 1$:
   $$T_{\mathrm{ev}}\le 2n + \left\lfloor\frac{I}{h}\right\rfloor,\qquad M_p\le 6m + \left\lfloor\frac{1188m^2}{h}\right\rfloor,\qquad D_p\le 3h.$$
3. **Balanced incidence and rich supports** ([SweepIncidence.lean](SweepIncidence.lean), [SweepRichSupports.lean](SweepRichSupports.lean)):
   Setting $A=\max(C_{\mathrm{loc}},1)$ and $h=Ag^9$ combines both $I/h$ event-duplication terms into $28I/g$, which absorbs into $I$ for $g\ge 112$. Exhausting four regimes (degenerate, $r^2\ge 18n$ via Cauchy–Schwarz + `Support.nine`, $r<4378$ via $m\le 10An^9$, and $4378\le r < \sqrt{18n}$ via `Nat.find` for $g$) proves `rich_supports_bound_two`:
   $$m\,r^{17} \le 2C_1^{\mathrm{base}}\,n^9 + 2C_2^{\mathrm{base}}\,n\,r^{16},$$
   with $C_1^{\mathrm{base}}=448^9\cdot 85536^8$ and $C_2^{\mathrm{base}}=1076614867166036$.
4. **Zero-log dyadic pair-mass bound** ([Phase7Traces.lean](Phase7Traces.lean), [SweepPairMass.lean](SweepPairMass.lean)):
   Summing over dyadic shells $[2^k \mathrm{lo}, 2^{k+1}\mathrm{lo})$ with geometric weights yields `pair_mass_bound_two` with no $\log n$ factor:
   $$\mathrm{lo}^{15}\,\mathrm{mass}(S,S,\mathrm{RichPairAt}(\mathrm{lo},\mathrm{hi})) \le 16 C_1^{\mathrm{base}} n^9 + 32 C_2^{\mathrm{base}} n\,\mathrm{hi}\,\mathrm{lo}^{15}.$$

## 3. Non-circular $23/15$ closure

- **Unconditional `SmallConics`** ([Phase7Conics.lean](Phase7Conics.lean)): wraps `Chords.exclude` ([CConic.lean](CConic.lean)) directly from $n\ge 10^9$ and $10^9 D\le n^2$ with no `InRange S` assumption.
- **Arbitrary-scale budgets** ([Phase7Scale.lean](Phase7Scale.lean)): generalizes `phase7_endpoint_actual` to $t=As^7$ for any $A\ge 3$ and $M\ge 1.2\times 10^9 A$, keeping $L=225s^{14}$, $\Delta=s^8$, $J=s^{12}$ fixed. Choosing $A=\mathrm{scaleA}(C_1)$ first, then $M=\mathrm{scaleM}(C_1,C_2)$, $C_{D_0}=10M^{15}$, and $N_{D_0}=300^{15}$ is strictly acyclic and forces `6000000 * RichPairAt ≤ n^2`.
- **Unconditional Theorem $D_0$ & semantics** ([Phase7Endpoint.lean](Phase7Endpoint.lean), [Phase7Complete.lean](Phase7Complete.lean), [Phase7Semantics.lean](Phase7Semantics.lean)): closes `theorem_D0`, the sequence theorem `theorem_D0_little_o` ($D=o(n^{23/15})$), `theorem_D0_fixed_alpha` ($\forall\alpha<23/15$), `theorem_D0_exp_153` ($D^{100}\le n^{153}$), canonical parent uniqueness (`theorem_D0_canonical_unique`), unique nearest parent (`theorem_D0_unique_nearest`), two-sided edit distance (`theorem_D0_two_sided_edit`), and raw `Finset (ℝ × ℝ)` consumer semantics (`theorem_D0_raw_real`, `theorem_D0_raw_little_o`, `theorem_D0_raw_fixed_alpha`).
