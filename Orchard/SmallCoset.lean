import Orchard.SmallHoles

/-!
# The small-complement coset

For the region `OrchardLosses.Small`, translations of loss at most
three eighths of the set form a subgroup. Its translate through a
low-deficit point has at most four outliers. The mean loss and the
complementary count then bound the holes.
-/

namespace Orchard.SmoothBudget

open Finset OrchardLosses

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ : G} {A : Finset G} {k : ℕ} {D : Finset (G × G)}

theorem small_gap (h : SmoothBudget κ A k D) (hs : Small A.card k) (g : G) :
    8 * (lostBy A g).card ≤ 3 * A.card ∨ A.card - 15 ≤ (lostBy A g).card := by
  have hc := h.card
  have h₁ := (translation_product_le_missingPairs κ A g).trans h.missingPairs_le
  have h₂ := h.translation_defect_le g
  have := gap_small _ _ _ hs h₁ (h₂.trans (by omega))
  omega

theorem small_subgroup (h : SmoothBudget κ A k D) (hs : Small A.card k) :
    TranslationGap A (3 * A.card / 8) := by
  have hm := hs.1
  refine ⟨by omega, fun g hg => ?_⟩
  have := h.small_gap hs g
  omega

/-- The actual coset and the two populations used by the reinsertion bound. -/
theorem small_coset (h : SmoothBudget κ A k D) (hs : Small A.card k) :
    ∃ C : Finset G, CompletionClosed κ C ∧ (A \ C).card ≤ 4 ∧
      8 * (C \ A).card ≤ 3 * (A ∩ C).card := by
  obtain ⟨hm, hk, hmk⟩ := hs
  have hs : Small A.card k := ⟨hm, hk, hmk⟩
  obtain ⟨x, _, hx⟩ := h.exists_row (by omega)
  let b := 3 * A.card / 8
  let C := shortCoset A b x
  have ht : TranslationGap A b := h.small_subgroup hs
  have hl (g : G) (hg : b < (lostBy A g).card) : A.card - 15 ≤ (lostBy A g).card := by
    have := h.small_gap hs g
    unfold b at hg
    omega
  have hq := (h.outlier_charges hx ht.small hl (by omega)).1
  rw [show ((A.card - 15 : ℕ) : ℤ) - 2 * k - 4 = (A.card : ℤ) - 2 * k - 19 by omega] at hq
  obtain ⟨he, hclose⟩ := close_small _ _ _ hs hq
  change ((A \ C).card : ℤ) ≤ 4 at he
  have hu : ((A ∩ C).card : ℤ) = (A.card : ℤ) - (A \ C).card := by
    have := card_sdiff_add_card_inter A C
    omega
  have hc : CompletionClosed κ C := by
    by_contra hn
    have ha := ((ht.subAddClosed x).missingPairs_ge_of_not_closed hn A).trans h.missingPairs_le
    change ((A ∩ C).card : ℤ) * (((A ∩ C).card : ℤ) - (A \ C).card) ≤ _ at ha
    rw [hu, show (A.card : ℤ) - (A \ C).card - (A \ C).card =
      (A.card : ℤ) - 2 * (A \ C).card by omega] at ha
    exact (not_lt_of_ge ha) hclose
  have hn : (C.card : ℤ) = ((A ∩ C).card : ℤ) + (C \ A).card := by
    have hy := card_sdiff_add_card_inter C A
    rw [inter_comm] at hy
    omega
  have hmean : 8 * (((A ∩ C).card : ℤ) * (C \ A).card) ≤
      (((A ∩ C).card : ℤ) + (C \ A).card) * (3 * (A.card : ℤ)) := by
    have hh : ((A ∩ C).card : ℤ) * (C \ A).card ≤ (C.card : ℤ) * b := by
      exact_mod_cast ht.card_holes x
    rw [← hn]
    calc
      _ ≤ 8 * ((C.card : ℤ) * b) := mul_le_mul_of_nonneg_left hh (by decide)
      _ = (C.card : ℤ) * (8 * b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold b; omega) (by omega)
  obtain ⟨h₁, h₂⟩ := h.hole_inequalities hc
  have hr := holes_small _ _ _ _ _ hs hu (by omega) he (by omega) hmean (h₁.trans h₂)
  exact ⟨C, hc, by omega, by omega⟩

end Orchard.SmoothBudget

#print axioms Orchard.SmoothBudget.small_gap
#print axioms Orchard.SmoothBudget.small_subgroup
#print axioms Orchard.SmoothBudget.small_coset
