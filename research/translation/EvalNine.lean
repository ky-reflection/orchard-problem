import research.translation.EvalCubicBezout
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# 9-Tuple Linearly Independent Evaluation Vectors and Local Cubic Incidence Bound

Uses the 10-dimensional cubic evaluation embedding `evalVec : Point → (Fin 10 → ℝ)`
and the generalized Bézout bound (`EvalCubicBezout`) to prove:
1. Extension lemma: `< 9` points' evaluation vectors span at most `9` points of
   any full, line-free cubic trace `zeroSet S C.F`.
2. Scheme A (per-incidence 9-tuple existence starting at `p`): whenever
   `10 ≤ (zeroSet S C.F ∩ B).card` and `p ∈ zeroSet S C.F ∩ B`, there exists
   `u : Fin 9 → Point` with `u 0 = p`, `∀ i, u i ∈ zeroSet S C.F ∩ B`, and
   `LinearIndependent ℝ (fun i => evalVec (u i))`.
3. Per-incidence 9-tuple injection giving:
   - `block_bound_cubic_heavy`:
     `∑ X ∈ F_cubic.filter (fun X => 10 ≤ (X ∩ B).card), (X ∩ B).card ≤ B.card ^ 9`
   - `block_bound_cubic`:
     `∑ X ∈ F_cubic, (X ∩ B).card ≤ 9 * F_cubic.card + B.card ^ 9`
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC

open OrchardPlane (Form)

/-- Extension lemma: for any full, line-free real cubic `F` and any `j < 9`
points `u : Fin j → Point`, at most `9` points `q ∈ zeroSet S F` have
`evalVec q` in the linear span of `{evalVec (u i) | i : Fin j}`. -/
theorem card_filter_evalVec_mem_span_le_nine (S : Finset Point) {F : Form ℝ}
    (hf : F.full) (hl : F.noLine) {j : ℕ} (hj : j < 9) (u : Fin j → Point) :
    ((zeroSet S F).filter fun q =>
      evalVec q ∈ Submodule.span ℝ (Set.range fun i : Fin j => evalVec (u i))).card ≤ 9 := by
  obtain ⟨c, hcker, hcnspan⟩ := exists_ker_not_mem_span hj u F
  let G : Form ℝ := ofCoeffs c
  have hGc : formCoeffs G = c := formCoeffs_ofCoeffs c
  have hGnd : formCoeffs G ≠ 0 ∧ OrchardPlane.differentForms F G :=
    not_mem_span_iff_nonzero_and_different.mp (by rwa [hGc])
  have hsub :
      ((zeroSet S F).filter fun q =>
        evalVec q ∈ Submodule.span ℝ (Set.range fun i : Fin j => evalVec (u i))) ⊆
      ((zeroSet S F).filter fun q => G.value q.1 q.2 = 0) := by
    intro q hq
    obtain ⟨hqZ, hqspan⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨hqZ, ?_⟩
    have hdot := dotProduct_eq_zero_of_mem_span hcker hqspan
    rwa [dotProduct_evalVec_eq_value] at hdot
  exact (card_le_card hsub).trans (filter_zeroSet_le_nine S hf hl hGnd.1 hGnd.2)

/-- Curve-packaged form of `card_filter_evalVec_mem_span_le_nine`. -/
theorem curve_card_filter_evalVec_mem_span_le_nine (S : Finset Point) (C : ProjectiveCubic.Curve)
    {j : ℕ} (hj : j < 9) (u : Fin j → Point) :
    ((zeroSet S C.F).filter fun q =>
      evalVec q ∈ Submodule.span ℝ (Set.range fun i : Fin j => evalVec (u i))).card ≤ 9 :=
  card_filter_evalVec_mem_span_le_nine S C.full C.noLine hj u

/-- Appending a vector outside the span of a linearly independent `Fin n`-family
preserves linear independence. -/
private theorem linearIndependent_fin_snoc {n : ℕ} {v : Fin n → (Fin 10 → ℝ)}
    {w : Fin 10 → ℝ} (hli : LinearIndependent ℝ v)
    (hw : w ∉ Submodule.span ℝ (Set.range v)) :
    LinearIndependent ℝ (Fin.snoc v w) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
  have hlast : g (Fin.last n) = 0 := by
    by_contra hne
    have h1 : g (Fin.last n) • w = -(∑ i : Fin n, g i.castSucc • v i) :=
      eq_neg_of_add_eq_zero_right hg
    have hw_eq : w = (-(g (Fin.last n))⁻¹) • (∑ i : Fin n, g i.castSucc • v i) := by
      have h2 := congrArg ((g (Fin.last n))⁻¹ • ·) h1
      simpa [inv_smul_smul₀ hne, smul_neg, neg_smul] using h2
    have hsum_mem : (∑ i : Fin n, g i.castSucc • v i) ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact hw (hw_eq ▸ Submodule.smul_mem _ _ hsum_mem)
  rw [hlast, zero_smul, add_zero] at hg
  have hcast : ∀ i : Fin n, g i.castSucc = 0 := Fintype.linearIndependent_iff.mp hli _ hg
  intro i
  refine Fin.lastCases ?_ ?_ i
  · exact hlast
  · exact hcast

/-- Inductive builder for `1 ≤ k ≤ 9` points in `zeroSet S F ∩ B` starting at `p`
with linearly independent 10D evaluation vectors. -/
theorem exists_k_evalVec_linearIndependent_starting_at (S : Finset Point) {F : Form ℝ}
    (hf : F.full) (hl : F.noLine) (B : Finset Point)
    (h10 : 10 ≤ (zeroSet S F ∩ B).card) {p : Point} (hp : p ∈ zeroSet S F ∩ B) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 9 →
      ∃ u : Fin k → Point,
        (∀ hk : 0 < k, u ⟨0, hk⟩ = p) ∧
        (∀ i : Fin k, u i ∈ zeroSet S F ∩ B) ∧
        LinearIndependent ℝ (fun i : Fin k => evalVec (u i)) := by
  intro k
  induction k with
  | zero =>
    intro h1 _
    omega
  | succ m ih =>
    intro _ hm9
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨fun _ => p, fun _ => rfl, fun _ => hp, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      have hsum : g 0 • evalVec p = 0 := by simpa using hg
      exact (smul_eq_zero.mp hsum).resolve_right (evalVec_ne_zero p)
    · have hm1 : 1 ≤ m := by omega
      have hmlt9 : m < 9 := by omega
      obtain ⟨u, hu0, humem, huli⟩ := ih hm1 (by omega)
      let W : Submodule ℝ (Fin 10 → ℝ) :=
        Submodule.span ℝ (Set.range fun i : Fin m => evalVec (u i))
      let A : Finset Point := (zeroSet S F ∩ B).filter fun q => evalVec q ∈ W
      have hAsub : A ⊆ (zeroSet S F).filter fun q => evalVec q ∈ W := by
        intro q hq
        obtain ⟨hqXB, hqW⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨(mem_inter.mp hqXB).1, hqW⟩
      have hAle : A.card ≤ 9 :=
        (card_le_card hAsub).trans (card_filter_evalVec_mem_span_le_nine S hf hl hmlt9 u)
      have hdiff_pos : 0 < ((zeroSet S F ∩ B) \ A).card := by
        have hsubA : A ⊆ zeroSet S F ∩ B := filter_subset _ _
        have hadd := card_sdiff_add_card_eq_card hsubA
        omega
      obtain ⟨q, hq⟩ := card_pos.mp hdiff_pos
      obtain ⟨hqXB, hqnA⟩ := mem_sdiff.mp hq
      have hqnW : evalVec q ∉ W := fun hW => hqnA (mem_filter.mpr ⟨hqXB, hW⟩)
      let u' : Fin (m + 1) → Point := Fin.snoc u q
      refine ⟨u', ?_, ?_, ?_⟩
      · intro _
        have h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = (⟨0, hm1⟩ : Fin m).castSucc := rfl
        rw [h0]
        simp only [u', Fin.snoc_castSucc]
        exact hu0 hm1
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa [u'] using hqXB
        · intro j
          simpa [u'] using humem j
      · have heq : (fun i : Fin (m + 1) => evalVec (u' i)) =
            Fin.snoc (fun j : Fin m => evalVec (u j)) (evalVec q) := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [u']
          · intro j
            simp [u']
        rw [heq]
        exact linearIndependent_fin_snoc huli hqnW

/-- Scheme A (per-incidence 9-tuple existence starting at `p`): whenever
`10 ≤ (zeroSet S C.F ∩ B).card` and `p ∈ zeroSet S C.F ∩ B`, there exist `9`
points in `zeroSet S C.F ∩ B` starting at `p` whose 10D evaluation vectors are
linearly independent over `ℝ`. -/
theorem exists_nine_evalVec_linearIndependent_starting_at
    (S : Finset Point) (C : ProjectiveCubic.Curve) (B : Finset Point)
    (h10 : 10 ≤ (zeroSet S C.F ∩ B).card) {p : Point} (hp : p ∈ zeroSet S C.F ∩ B) :
    ∃ u : Fin 9 → Point,
      u 0 = p ∧
      (∀ i : Fin 9, u i ∈ zeroSet S C.F ∩ B) ∧
      LinearIndependent ℝ (fun i : Fin 9 => evalVec (u i)) := by
  obtain ⟨u, hu0, humem, huli⟩ :=
    exists_k_evalVec_linearIndependent_starting_at S C.full C.noLine B h10 hp 9 (by decide) le_rfl
  exact ⟨u, hu0 (by decide), humem, huli⟩

/-- Heavy local incidences of full line-free cubic traces in a block `B` are
bounded by `|B|^9` via a per-incidence 9-tuple injection `(X, p) ↦ u : Fin 9 → B`. -/
theorem block_bound_cubic_heavy {S : Finset Point} {F_cubic : Finset (Finset Point)}
    (hf : ∀ X ∈ F_cubic, ∃ C : ProjectiveCubic.Curve, X = zeroSet S C.F) (B : Finset Point) :
    ∑ X ∈ F_cubic.filter (fun X => 10 ≤ (X ∩ B).card), (X ∩ B).card ≤ B.card ^ 9 := by
  let G := F_cubic.filter fun X => 10 ≤ (X ∩ B).card
  let I := G.sigma fun X => X ∩ B
  have hex (e : I) : ∃ u : Fin 9 → Point,
      u 0 = e.val.2 ∧
      (∀ i : Fin 9, u i ∈ e.val.1 ∩ B) ∧
      LinearIndependent ℝ (fun i : Fin 9 => evalVec (u i)) := by
    have hmem := mem_sigma.mp e.property
    obtain ⟨hX_mem, h10⟩ := mem_filter.mp hmem.1
    obtain ⟨C, hXC⟩ := hf e.val.1 hX_mem
    have h10' : 10 ≤ (zeroSet S C.F ∩ B).card := by rwa [← hXC]
    have hp' : e.val.2 ∈ zeroSet S C.F ∩ B := hXC ▸ hmem.2
    obtain ⟨u, hu0, humem, huli⟩ :=
      exists_nine_evalVec_linearIndependent_starting_at S C B h10' hp'
    exact ⟨u, hu0, fun i => by rw [hXC]; exact humem i, huli⟩
  choose u hu0 humem huli using hex
  let φ : I → (Fin 9 → B) := fun e i => ⟨u e i, (mem_inter.mp (humem e i)).2⟩
  have hφinj : Function.Injective φ := by
    intro e₁ e₂ hEq
    have huEq : ∀ i : Fin 9, u e₁ i = u e₂ i := fun i =>
      congrArg Subtype.val (congrFun hEq i)
    have hpEq : e₁.val.2 = e₂.val.2 := by
      rw [← hu0 e₁, ← hu0 e₂, huEq 0]
    have hXEq : e₁.val.1 = e₂.val.1 := by
      have h1G := (mem_sigma.mp e₁.property).1
      have h2G := (mem_sigma.mp e₂.property).1
      obtain ⟨C₁, hX₁⟩ := hf _ (mem_filter.mp h1G).1
      obtain ⟨C₂, hX₂⟩ := hf _ (mem_filter.mp h2G).1
      have hC₁ : ∀ i : Fin 9, C₁.F.value (u e₁ i).1 (u e₁ i).2 = 0 := by
        intro i
        have hi := (mem_inter.mp (humem e₁ i)).1
        rw [hX₁] at hi
        exact (mem_zeroSet.mp hi).2
      have hC₂ : ∀ i : Fin 9, C₂.F.value (u e₁ i).1 (u e₁ i).2 = 0 := by
        intro i
        have hi := (mem_inter.mp (humem e₂ i)).1
        rw [hX₂, ← huEq i] at hi
        exact (mem_zeroSet.mp hi).2
      rw [hX₁, hX₂]
      exact zeroSet_eq_of_nine_linearIndependent (huli e₁) C₁.full C₂.full hC₁ hC₂
    exact Subtype.ext (Sigma.ext hXEq (heq_of_eq hpEq))
  have hcard : Fintype.card I ≤ Fintype.card (Fin 9 → B) :=
    Fintype.card_le_of_injective φ hφinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcard
  rwa [card_sigma] at hcard

/-- Local incidence bound for a family of full line-free cubic traces on any block `B`. -/
theorem block_bound_cubic {S : Finset Point} {F_cubic : Finset (Finset Point)}
    (hf : ∀ X ∈ F_cubic, ∃ C : ProjectiveCubic.Curve, X = zeroSet S C.F) (B : Finset Point) :
    ∑ X ∈ F_cubic, (X ∩ B).card ≤ 9 * F_cubic.card + B.card ^ 9 := by
  let G := F_cubic.filter fun X => 10 ≤ (X ∩ B).card
  have hsub : G ⊆ F_cubic := filter_subset _ _
  have hhi : ∑ X ∈ G, (X ∩ B).card ≤ B.card ^ 9 := block_bound_cubic_heavy hf B
  have hlo : ∑ X ∈ F_cubic \ G, (X ∩ B).card ≤ (F_cubic \ G).card * 9 := by
    apply sum_le_card_nsmul
    intro X hx
    obtain ⟨hX, hnG⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun bad => hnG (mem_filter.mpr ⟨hX, bad⟩)
  have hcard : (F_cubic \ G).card ≤ F_cubic.card := card_le_card sdiff_subset
  rw [← sum_sdiff hsub]
  omega

#print axioms card_filter_evalVec_mem_span_le_nine
#print axioms curve_card_filter_evalVec_mem_span_le_nine
#print axioms exists_k_evalVec_linearIndependent_starting_at
#print axioms exists_nine_evalVec_linearIndependent_starting_at
#print axioms block_bound_cubic_heavy
#print axioms block_bound_cubic

end Orchard.RealRows.TheoremC
