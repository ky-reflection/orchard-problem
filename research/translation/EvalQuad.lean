import Orchard.ConicSections
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# Separate Local Incidence Bound for Line-Free Quadratics (`O(|B|^5)`)

Uses a per-incidence 5-tuple injection `(X, p) ↦ (p, u₁, u₂, u₃, u₄) : Fin 5 → B`
together with `Orchard.RealRows.Quad.LineFree.common_le_four` to prove:
- `∑ X ∈ F.filter (5 ≤ (X ∩ B).card), (X ∩ B).card ≤ B.card ^ 5`
- `∑ X ∈ F, (X ∩ B).card ≤ 4 * F.card + B.card ^ 5`
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC

variable {S : Finset Point} {F : Finset (Finset Point)}

/-- Given `5 ≤ A.card` and `p ∈ A`, there exist 5 pairwise distinct points in `A`
starting at `p`. -/
theorem exists_five_distinct_starting_at {A : Finset Point} {p : Point}
    (h5 : 5 ≤ A.card) (hp : p ∈ A) :
    ∃ u : Fin 5 → Point, u 0 = p ∧ (∀ i : Fin 5, u i ∈ A) ∧ Function.Injective u := by
  have h4 : 4 ≤ (A.erase p).card := by
    have := card_erase_add_one hp
    omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq h4
  let e : Fin 4 ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let u : Fin 5 → Point := Fin.cons p (fun j : Fin 4 => (e j).val)
  refine ⟨u, rfl, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · simpa [u] using hp
    · intro j
      simpa [u] using (mem_erase.mp (hTsub (e j).property)).2
  · intro i₁ i₂ heq
    revert heq
    refine Fin.cases ?_ ?_ i₁ <;> refine Fin.cases ?_ ?_ i₂
    · intro _; rfl
    · intro j₂ heq'
      have hne : (e j₂).val ≠ p := (mem_erase.mp (hTsub (e j₂).property)).1
      exact (hne (by simpa [u] using heq'.symm)).elim
    · intro j₁ heq'
      have hne : (e j₁).val ≠ p := (mem_erase.mp (hTsub (e j₁).property)).1
      exact (hne (by simpa [u] using heq')).elim
    · intro j₂ j₁ heq'
      have hj : e j₁ = e j₂ := Subtype.ext (by simpa [u] using heq')
      exact congrArg Fin.succ (e.injective hj)

/-- Heavy local incidences of line-free quadratic traces in a block `B` are bounded
by `|B|^5` via a per-incidence 5-tuple injection. -/
theorem block_bound_quad_heavy
    (hf : ∀ X ∈ F, ∃ Q : Quad, Q.LineFree ∧ X = Q.trace S) (B : Finset Point) :
    ∑ X ∈ F.filter (fun X => 5 ≤ (X ∩ B).card), (X ∩ B).card ≤ B.card ^ 5 := by
  let G := F.filter fun X => 5 ≤ (X ∩ B).card
  let I := G.sigma fun X => X ∩ B
  have hex (e : I) : ∃ u : Fin 5 → Point,
      u 0 = e.val.2 ∧ (∀ i : Fin 5, u i ∈ e.val.1 ∩ B) ∧ Function.Injective u := by
    have hmem := mem_sigma.mp e.property
    exact exists_five_distinct_starting_at (mem_filter.mp hmem.1).2 hmem.2
  choose u hu0 humem huinj using hex
  let φ : I → (Fin 5 → B) := fun e i => ⟨u e i, (mem_inter.mp (humem e i)).2⟩
  have hφinj : Function.Injective φ := by
    intro e₁ e₂ hEq
    have huEq : ∀ i : Fin 5, u e₁ i = u e₂ i := fun i =>
      congrArg Subtype.val (congrFun hEq i)
    have hpEq : e₁.val.2 = e₂.val.2 := by
      rw [← hu0 e₁, ← hu0 e₂, huEq 0]
    have hXEq : e₁.val.1 = e₂.val.1 := by
      by_contra hne
      have h1G := (mem_sigma.mp e₁.property).1
      have h2G := (mem_sigma.mp e₂.property).1
      obtain ⟨Q₁, hQ₁, hX₁⟩ := hf _ (mem_filter.mp h1G).1
      obtain ⟨Q₂, hQ₂, hX₂⟩ := hf _ (mem_filter.mp h2G).1
      have hdiff : ∃ q, ¬ (Q₂.On q ↔ Q₁.On q) := by
        by_contra! h
        apply hne
        rw [hX₁, hX₂]
        ext q
        rw [Quad.mem_trace, Quad.mem_trace, h]
      let A : Finset Point := Finset.univ.image (u e₁)
      have hAcard : A.card = 5 := by
        rw [card_image_of_injective _ (huinj e₁), card_fin]
      have hAsub : A ⊆ e₁.val.1 ∩ e₂.val.1 := by
        intro q hq
        obtain ⟨i, _, rfl⟩ := mem_image.mp hq
        exact mem_inter.mpr ⟨(mem_inter.mp (humem e₁ i)).1,
          by rw [huEq i]; exact (mem_inter.mp (humem e₂ i)).1⟩
      have hle4 : A.card ≤ 4 := by
        apply hQ₁.common_le_four hQ₂ hdiff
        intro q hq
        obtain ⟨hq₁, hq₂⟩ := mem_inter.mp (hAsub hq)
        rw [hX₁] at hq₁
        rw [hX₂] at hq₂
        exact ⟨(Quad.mem_trace.mp hq₁).2, (Quad.mem_trace.mp hq₂).2⟩
      omega
    exact Subtype.ext (Sigma.ext hXEq (heq_of_eq hpEq))
  have hcard : Fintype.card I ≤ Fintype.card (Fin 5 → B) :=
    Fintype.card_le_of_injective φ hφinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcard
  rwa [card_sigma] at hcard

/-- Local incidence bound for a family of line-free quadratic traces on any block `B`. -/
theorem block_bound_quad
    (hf : ∀ X ∈ F, ∃ Q : Quad, Q.LineFree ∧ X = Q.trace S) (B : Finset Point) :
    ∑ X ∈ F, (X ∩ B).card ≤ 4 * F.card + B.card ^ 5 := by
  let G := F.filter fun X => 5 ≤ (X ∩ B).card
  have hsub : G ⊆ F := filter_subset _ _
  have hhi : ∑ X ∈ G, (X ∩ B).card ≤ B.card ^ 5 := block_bound_quad_heavy hf B
  have hlo : ∑ X ∈ F \ G, (X ∩ B).card ≤ (F \ G).card * 4 := by
    apply sum_le_card_nsmul
    intro X hx
    obtain ⟨hX, hnG⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun bad => hnG (mem_filter.mpr ⟨hX, bad⟩)
  have hcard : (F \ G).card ≤ F.card := card_le_card sdiff_subset
  rw [← sum_sdiff hsub]
  omega

#print axioms exists_five_distinct_starting_at
#print axioms block_bound_quad_heavy
#print axioms block_bound_quad

end Orchard.RealRows.TheoremC
