import Orchard.SmallTranslation

/-!
# Complementary failures in a closed coset

Given one retained point and one hole, their completion belongs to
exactly one side of the partition. The two resulting bijections count
the failures in the retained set and the failures in the holes.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {κ : G} {B C : Finset G}

theorem CompletionClosed.complementary (hc : CompletionClosed κ C) (hb : B ⊆ C) :
    (missingPairs κ B).card + (missingPairs κ (C \ B)).card = B.card * (C \ B).card := by
  let R := C \ B
  let P := B ×ˢ R
  have he (x y : G) : κ - (x + (κ - (x + y))) = y := by abel
  have hf (x y : G) : κ - (y + (κ - (x + y))) = x := by abel
  have h₁ : (P.filter fun a => κ - (a.1 + a.2) ∈ B).card = (missingPairs κ B).card := by
    apply card_bij (fun a _ => (a.1, κ - (a.1 + a.2)))
    · intro a ha
      obtain ⟨hp, hz⟩ := mem_filter.mp ha
      obtain ⟨hx, hy⟩ := mem_product.mp hp
      exact mem_missingPairs.mpr ⟨hx, hz, by simpa only [he] using (mem_sdiff.mp hy).2⟩
    · rintro ⟨x, y⟩ _ ⟨v, w⟩ _ h
      simp only [Prod.mk.injEq, sub_right_inj] at h
      obtain ⟨rfl, h⟩ := h
      exact Prod.ext rfl (add_left_cancel h)
    · rintro ⟨x, y⟩ ha
      obtain ⟨hx, hy, hz⟩ := mem_missingPairs.mp ha
      have hr : κ - (x + y) ∈ R := mem_sdiff.mpr ⟨hc _ (hb hx) _ (hb hy), hz⟩
      refine ⟨(x, κ - (x + y)), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hr⟩, ?_⟩,
        Prod.ext rfl (he x y)⟩
      simpa only [he] using hy
  have h₂ : (P.filter fun a => κ - (a.1 + a.2) ∉ B).card = (missingPairs κ R).card := by
    apply card_bij (fun a _ => (a.2, κ - (a.1 + a.2)))
    · intro a ha
      obtain ⟨hp, hz⟩ := mem_filter.mp ha
      obtain ⟨hx, hy⟩ := mem_product.mp hp
      refine mem_missingPairs.mpr ⟨hy, mem_sdiff.mpr ⟨hc _ (hb hx) _ (mem_sdiff.mp hy).1, hz⟩,
        fun hm => ?_⟩
      exact (mem_sdiff.mp hm).2 (by simpa only [hf] using hx)
    · rintro ⟨x, y⟩ _ ⟨v, w⟩ _ h
      simp only [Prod.mk.injEq, sub_right_inj] at h
      obtain ⟨rfl, h⟩ := h
      exact Prod.ext (add_right_cancel h) rfl
    · rintro ⟨x, y⟩ ha
      obtain ⟨hx, hy, hz⟩ := mem_missingPairs.mp ha
      have hbz : κ - (x + y) ∈ B := by
        by_contra hn
        exact hz (mem_sdiff.mpr ⟨hc _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1, hn⟩)
      have he' : κ - ((κ - (x + y)) + x) = y := by abel
      refine ⟨(κ - (x + y), x), mem_filter.mpr ⟨mem_product.mpr ⟨hbz, hx⟩, ?_⟩,
        Prod.ext rfl he'⟩
      simpa only [he'] using (mem_sdiff.mp hy).2
  change (missingPairs κ B).card + (missingPairs κ R).card = B.card * R.card
  rw [← h₁, ← h₂, ← card_product]
  exact card_filter_add_card_filter_not _

theorem CompletionClosed.missingPairs_ge_holes (hc : CompletionClosed κ C) (hb : B ⊆ C) :
    ((C \ B).card : ℤ) * ((B.card : ℤ) - (C \ B).card) ≤ (missingPairs κ B).card := by
  have hh := hc.complementary hb
  have hs : missingPairs κ (C \ B) ⊆ (C \ B) ×ˢ (C \ B) := filter_subset _ _
  have h := card_le_card hs
  rw [card_product] at h
  rw [mul_sub, mul_comm _ (B.card : ℤ)]
  omega

/-- Deduct the cost of both cross rectangles before estimating the number of holes. -/
theorem SmoothBudget.hole_inequalities {A : Finset G} {k : ℕ} {D : Finset (G × G)}
    (h : SmoothBudget κ A k D) (hc : CompletionClosed κ C) :
    let m := (A.card : ℤ)
    let u := ((A ∩ C).card : ℤ)
    let e := ((A \ C).card : ℤ)
    let r := ((C \ A).card : ℤ)
    r * (u - r) ≤ (missingPairs κ (A ∩ C)).card ∧
    ((missingPairs κ (A ∩ C)).card : ℤ) ≤ m * (k + 3) + 2 * k - 8 - 2 * e * (u - e) := by
  dsimp only
  have hh := hc.missingPairs_ge_holes (B := A ∩ C) inter_subset_right
  rw [sdiff_inter_self_right] at hh
  exact ⟨hh, le_sub_iff_add_le.mpr ((hc.missingPairs_ge_cross A).trans h.missingPairs_le)⟩

end Orchard

#print axioms Orchard.CompletionClosed.complementary
#print axioms Orchard.CompletionClosed.missingPairs_ge_holes
#print axioms Orchard.SmoothBudget.hole_inequalities
