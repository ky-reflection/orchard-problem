import Orchard.SmallUpper
import triples.orchard_quarter

/-!
# The quarter-size range

Use both defect rectangles to enlarge the range of complements. At
most two smooth outliers remain. Restricting to the selected coset
does not increase the loss of any short translation.
-/

namespace Orchard

open Finset OrchardQuarter

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ : G} {A : Finset G} {k b : ℕ} {D : Finset (G × G)}

theorem TranslationGap.add_mem (h : TranslationGap A b) {p x g : G}
    (hx : x ∈ shortCoset A b p) (hg : g ∈ shortTranslations A b) :
    x + g ∈ shortCoset A b p := by
  rw [mem_shortCoset h.small, ← h.mem_subgroup, show x + g - p = (x - p) + g by abel]
  exact h.subgroup.add_mem ((mem_shortCoset h.small).mp hx) ((mem_shortTranslations h.small).mp hg)

theorem TranslationGap.lostBy_inter_le (h : TranslationGap A b) (p : G) {g : G}
    (hg : g ∈ shortTranslations A b) :
    (lostBy (A ∩ shortCoset A b p) g).card ≤ b := by
  refine le_trans ?_ ((mem_shortTranslations h.small).mp hg)
  apply card_le_card
  intro x hx
  obtain ⟨hx, hn⟩ := mem_lostBy.mp hx
  obtain ⟨hx, hc⟩ := mem_inter.mp hx
  exact mem_lostBy.mpr ⟨hx, fun ha => hn (mem_inter.mpr ⟨ha, h.add_mem hc hg⟩)⟩

namespace SmoothBudget

theorem quarter_gap (h : SmoothBudget κ A k D) (hr : Region A.card k) (g : G) :
    2 * (lostBy A g).card ≤ A.card - 8 ∨ A.card - 5 ≤ (lostBy A g).card := by
  have hc := h.card
  have h₁ := (translation_product_le_missingPairs κ A g).trans h.missingPairs_le
  have h₂ := h.translation_defect_le g
  have := OrchardQuarter.split hr h₁ (h₂.trans (by omega))
  omega

theorem quarter_subgroup (h : SmoothBudget κ A k D) (hr : Region A.card k) :
    TranslationGap A ((A.card - 8) / 2) := by
  have hm := hr.1
  refine ⟨by omega, fun g hg => ?_⟩
  have := h.quarter_gap hr g
  omega

theorem quarter_coset (h : SmoothBudget κ A k D) (hr : Region A.card k) :
    ∃ p ∈ A, let C := shortCoset A ((A.card - 8) / 2) p
      CompletionClosed κ C ∧ (A \ C).card ≤ 2 := by
  have hm := hr.1
  have hk := hr.2.2
  obtain ⟨x, hx, hx'⟩ := h.exists_row (by omega)
  let b := (A.card - 8) / 2
  let C := shortCoset A b x
  have ht : TranslationGap A b := h.quarter_subgroup hr
  have hl (g : G) (hg : b < (lostBy A g).card) : A.card - 5 ≤ (lostBy A g).card := by
    have := h.quarter_gap hr g
    unfold b at hg
    omega
  have hq := h.outlier_charges hx' ht.small hl (by omega)
  dsimp only at hq
  rw [show ((A.card - 5 : ℕ) : ℤ) - 2 * k - 4 = (A.card : ℤ) - 2 * k - 9 by omega,
    mul_assoc 2 ((A \ C).card : ℤ)] at hq
  obtain ⟨he, hclose⟩ := outliers hr (by omega : (0 : ℤ) ≤ (A \ C).card) hq.1 hq.2
  refine ⟨x, hx, ?_, show (A \ C).card ≤ 2 by omega⟩
  have hu : ((A ∩ C).card : ℤ) = (A.card : ℤ) - (A \ C).card := by
    have := card_sdiff_add_card_inter A C
    omega
  by_contra hn
  have ha := ((ht.subAddClosed x).missingPairs_ge_of_not_closed hn A).trans h.missingPairs_le
  change ((A ∩ C).card : ℤ) * (((A ∩ C).card : ℤ) - (A \ C).card) ≤ _ at ha
  rw [hu, show (A.card : ℤ) - (A \ C).card - (A \ C).card =
    (A.card : ℤ) - 2 * (A \ C).card by omega] at ha
  exact (not_lt_of_ge ha) hclose

end SmoothBudget
end Orchard

#print axioms Orchard.TranslationGap.lostBy_inter_le
#print axioms Orchard.SmoothBudget.quarter_gap
#print axioms Orchard.SmoothBudget.quarter_coset
