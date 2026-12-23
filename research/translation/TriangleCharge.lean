import research.translation.TriangleWeights

/-! Pure finite charging bridge from labelled pair families to weighted-triangle
and global Cauchy–Schwarz bounds. -/
noncomputable section
open scoped Classical
open Finset
namespace Orchard.Grid

/-- Fibre upper bound `(F i j k).card ≤ (P i j).card * (P j k).card` via the map
`e ↦ (e.2, third e)`. -/
theorem fibre_card_le_mul_right {α ι : Type*} (BadPairs : Finset (α × α))
    (P : ι → ι → Finset α) (lbl : α × α → ι × ι × ι) (third : α × α → α)
    (i j k : ι)
    (hy : ∀ e ∈ BadPairs, lbl e = (i, j, k) → e.2 ∈ P i j)
    (hz : ∀ e ∈ BadPairs, lbl e = (i, j, k) → third e ∈ P j k)
    (hinj : ∀ e₁ ∈ BadPairs, ∀ e₂ ∈ BadPairs,
      lbl e₁ = (i, j, k) → lbl e₂ = (i, j, k) →
      e₁.2 = e₂.2 → third e₁ = third e₂ → e₁.1 = e₂.1) :
    (BadPairs.filter fun e => lbl e = (i, j, k)).card ≤ (P i j).card * (P j k).card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun e => (e.2, third e)) ?_ ?_
  · intro e he
    obtain ⟨heB, hlbl⟩ := mem_filter.mp he
    exact mem_product.mpr ⟨hy e heB hlbl, hz e heB hlbl⟩
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨h1B, h1l⟩ := mem_filter.mp he₁
    obtain ⟨h2B, h2l⟩ := mem_filter.mp he₂
    have h2 : e₁.2 = e₂.2 := congrArg Prod.fst heq
    have h3 : third e₁ = third e₂ := congrArg Prod.snd heq
    exact Prod.ext (hinj e₁ h1B e₂ h2B h1l h2l h2 h3) h2

/-- Fibre upper bound `(F i j k).card ≤ (P i j).card * (P k i).card` via the map
`e ↦ (e.2, e.1)`. -/
theorem fibre_card_le_mul_left {α ι : Type*} (BadPairs : Finset (α × α))
    (P : ι → ι → Finset α) (lbl : α × α → ι × ι × ι)
    (i j k : ι)
    (hx : ∀ e ∈ BadPairs, lbl e = (i, j, k) → e.1 ∈ P k i)
    (hy : ∀ e ∈ BadPairs, lbl e = (i, j, k) → e.2 ∈ P i j) :
    (BadPairs.filter fun e => lbl e = (i, j, k)).card ≤ (P i j).card * (P k i).card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun e => (e.2, e.1)) ?_ ?_
  · intro e he
    obtain ⟨heB, hlbl⟩ := mem_filter.mp he
    exact mem_product.mpr ⟨hy e heB hlbl, hx e heB hlbl⟩
  · intro e₁ _ e₂ _ heq
    exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)

/-- Optional symmetric fibre bound `(F i j k).card ≤ (P k i).card * (P j k).card` via
`e ↦ (e.1, third e)`. -/
theorem fibre_card_le_mul_opp {α ι : Type*} (BadPairs : Finset (α × α))
    (P : ι → ι → Finset α) (lbl : α × α → ι × ι × ι) (third : α × α → α)
    (i j k : ι)
    (hx : ∀ e ∈ BadPairs, lbl e = (i, j, k) → e.1 ∈ P k i)
    (hz : ∀ e ∈ BadPairs, lbl e = (i, j, k) → third e ∈ P j k)
    (hinj : ∀ e₁ ∈ BadPairs, ∀ e₂ ∈ BadPairs,
      lbl e₁ = (i, j, k) → lbl e₂ = (i, j, k) →
      e₁.1 = e₂.1 → third e₁ = third e₂ → e₁.2 = e₂.2) :
    (BadPairs.filter fun e => lbl e = (i, j, k)).card ≤ (P k i).card * (P j k).card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun e => (e.1, third e)) ?_ ?_
  · intro e he
    obtain ⟨heB, hlbl⟩ := mem_filter.mp he
    exact mem_product.mpr ⟨hx e heB hlbl, hz e heB hlbl⟩
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨h1B, h1l⟩ := mem_filter.mp he₁
    obtain ⟨h2B, h2l⟩ := mem_filter.mp he₂
    obtain ⟨h1, h3⟩ := Prod.mk.inj heq
    exact Prod.ext h1 (hinj e₁ h1B e₂ h2B h1l h2l h1 h3)

/-- Main pair-to-weighted-triangle charging theorem:
if every pair `e = (x, y) ∈ BadPairs` has label `(i, j, k) = lbl e ∈ I × I × I` with
`x ∈ P k i`, `y ∈ P i j`, `third e ∈ P j k`, all three pools of size `≥ t`, and
`(y, third e)` determines `x` on each `(i, j, k)`-fibre, then:
1. On every fibre, `F(i,j,k).card ≤ (P i j).card * (P j k).card` and
   `F(i,j,k).card ≤ (P i j).card * (P k i).card`.
2. Globally, `t ^ 2 * BadPairs.card ^ 2 ≤ (∑ i ∈ I, ∑ j ∈ I, (P i j).card ^ 2) ^ 3`. -/
theorem pair_map_triangle_bound {α ι : Type*} (I : Finset ι) (BadPairs : Finset (α × α))
    (P : ι → ι → Finset α) (lbl : α × α → ι × ι × ι) (third : α × α → α) (t : ℕ)
    (hmem : ∀ e ∈ BadPairs,
      let (i, j, k) := lbl e
      i ∈ I ∧ j ∈ I ∧ k ∈ I ∧
      e.1 ∈ P k i ∧ e.2 ∈ P i j ∧ third e ∈ P j k ∧
      t ≤ (P i j).card ∧ t ≤ (P j k).card ∧ t ≤ (P k i).card)
    (hinj : ∀ e₁ ∈ BadPairs, ∀ e₂ ∈ BadPairs,
      lbl e₁ = lbl e₂ → e₁.2 = e₂.2 → third e₁ = third e₂ → e₁.1 = e₂.1) :
    (∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I,
      (BadPairs.filter fun e => lbl e = (i, j, k)).card ≤ (P i j).card * (P j k).card ∧
      (BadPairs.filter fun e => lbl e = (i, j, k)).card ≤ (P i j).card * (P k i).card) ∧
    t ^ 2 * BadPairs.card ^ 2 ≤ (∑ i ∈ I, ∑ j ∈ I, (P i j).card ^ 2) ^ 3 := by
  let F : ι → ι → ι → Finset (α × α) := fun i j k => BadPairs.filter fun e => lbl e = (i, j, k)
  have hfib : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I,
      (F i j k).card ≤ (P i j).card * (P j k).card ∧
      (F i j k).card ≤ (P i j).card * (P k i).card := by
    intro i _ j _ k _
    refine ⟨?_, ?_⟩
    · exact fibre_card_le_mul_right BadPairs P lbl third i j k
        (fun e he hlbl => by have h := hmem e he; rw [hlbl] at h; exact h.2.2.2.2.1)
        (fun e he hlbl => by have h := hmem e he; rw [hlbl] at h; exact h.2.2.2.2.2.1)
        (fun e₁ h1 e₂ h2 l1 l2 hy hz => hinj e₁ h1 e₂ h2 (l1.trans l2.symm) hy hz)
    · exact fibre_card_le_mul_left BadPairs P lbl i j k
        (fun e he hlbl => by have h := hmem e he; rw [hlbl] at h; exact h.2.2.2.1)
        (fun e he hlbl => by have h := hmem e he; rw [hlbl] at h; exact h.2.2.2.2.1)
  refine ⟨hfib, ?_⟩
  have hsum : ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, (F i j k).card = BadPairs.card := by
    have hmaps : ∀ e ∈ BadPairs, lbl e ∈ I ×ˢ (I ×ˢ I) := by
      intro e he
      obtain ⟨hi, hj, hk, _⟩ := hmem e he
      exact mem_product.mpr ⟨hi, mem_product.mpr ⟨hj, hk⟩⟩
    have hpart := (card_eq_sum_card_fiberwise (f := lbl) (s := BadPairs) (t := I ×ˢ (I ×ˢ I)) hmaps).symm
    rw [sum_product] at hpart
    simpa only [sum_product, F] using hpart
  rw [← hsum]
  refine weighted_triangle_threshold I (fun i j => (P i j).card) (fun i j k => (F i j k).card) t
    (fun i hi j hj k hk => (hfib i hi j hj k hk).1)
    (fun i hi j hj k hk => (hfib i hi j hj k hk).2)
    ?_
  intro i _ j _ k _ hpos
  obtain ⟨e, he⟩ := card_pos.mp hpos
  obtain ⟨heB, hlbl⟩ := mem_filter.mp he
  have h := hmem e heB
  rw [hlbl] at h
  exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-- Convenience corollary plugging a global quadratic pool bound `∑ |P i j|^2 ≤ C * D`
into `pair_map_triangle_bound` (e.g. `C = 16` gives `t^2 * BadPairs.card^2 ≤ 4096 * D^3`). -/
theorem pair_map_triangle_bound_of_sq_sum {α ι : Type*} (I : Finset ι) (BadPairs : Finset (α × α))
    (P : ι → ι → Finset α) (lbl : α × α → ι × ι × ι) (third : α × α → α) {t C D : ℕ}
    (hmem : ∀ e ∈ BadPairs,
      let (i, j, k) := lbl e
      i ∈ I ∧ j ∈ I ∧ k ∈ I ∧
      e.1 ∈ P k i ∧ e.2 ∈ P i j ∧ third e ∈ P j k ∧
      t ≤ (P i j).card ∧ t ≤ (P j k).card ∧ t ≤ (P k i).card)
    (hinj : ∀ e₁ ∈ BadPairs, ∀ e₂ ∈ BadPairs,
      lbl e₁ = lbl e₂ → e₁.2 = e₂.2 → third e₁ = third e₂ → e₁.1 = e₂.1)
    (hsq : ∑ i ∈ I, ∑ j ∈ I, (P i j).card ^ 2 ≤ C * D) :
    t ^ 2 * BadPairs.card ^ 2 ≤ C ^ 3 * D ^ 3 := by
  have h := (pair_map_triangle_bound I BadPairs P lbl third t hmem hinj).2
  calc
    t ^ 2 * BadPairs.card ^ 2
        ≤ (∑ i ∈ I, ∑ j ∈ I, (P i j).card ^ 2) ^ 3 := h
    _ ≤ (C * D) ^ 3 := Nat.pow_le_pow_left hsq 3
    _ = C ^ 3 * D ^ 3 := mul_pow C D 3

/-- The `8/5` global Cauchy–Schwarz bound for join lines `OP`:
given at most `H ^ 2` distinct rich lines with `∑ s_j ^ 2 ≤ C * D`,
we have `(∑ s_j) ^ 2 ≤ C * H ^ 2 * D` in pure `ℕ`. -/
theorem join_line_global_cs {β : Type*} (L : Finset β) (s : β → ℕ) {C D H : ℕ}
    (hcard : L.card ≤ H ^ 2)
    (hsq : ∑ j ∈ L, s j ^ 2 ≤ C * D) :
    (∑ j ∈ L, s j) ^ 2 ≤ C * H ^ 2 * D := by
  have hcs := sum_sq_le_mul_sum_of_sq_le_mul L s (fun _ => 1) (fun j => s j ^ 2)
    (fun j _ => by simp)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hcs
  calc
    (∑ j ∈ L, s j) ^ 2
        ≤ L.card * ∑ j ∈ L, s j ^ 2 := hcs
    _ ≤ H ^ 2 * (C * D) := Nat.mul_le_mul hcard hsq
    _ = C * H ^ 2 * D := by ring

/-- Factor-of-2 variant when the number of join lines satisfies `2 * L.card ≤ H ^ 2`
(as from `L.card ≤ H * (H - 1) / 2`). -/
theorem join_line_global_cs_pairs {β : Type*} (L : Finset β) (s : β → ℕ) {C D H : ℕ}
    (hcard : 2 * L.card ≤ H ^ 2)
    (hsq : ∑ j ∈ L, s j ^ 2 ≤ C * D) :
    2 * (∑ j ∈ L, s j) ^ 2 ≤ C * H ^ 2 * D := by
  have hcs := sum_sq_le_mul_sum_of_sq_le_mul L s (fun _ => 1) (fun j => s j ^ 2)
    (fun j _ => by simp)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hcs
  calc
    2 * (∑ j ∈ L, s j) ^ 2
        ≤ 2 * (L.card * ∑ j ∈ L, s j ^ 2) := Nat.mul_le_mul_left 2 hcs
    _ = (2 * L.card) * ∑ j ∈ L, s j ^ 2 := by ring
    _ ≤ H ^ 2 * (C * D) := Nat.mul_le_mul hcard hsq
    _ = C * H ^ 2 * D := by ring

#print axioms fibre_card_le_mul_right
#print axioms fibre_card_le_mul_left
#print axioms fibre_card_le_mul_opp
#print axioms pair_map_triangle_bound
#print axioms pair_map_triangle_bound_of_sq_sum
#print axioms join_line_global_cs
#print axioms join_line_global_cs_pairs

end Orchard.Grid
