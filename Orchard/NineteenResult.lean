import Orchard.Nineteen
import Orchard.PairCount

/-!
# A concrete obstruction to the continuous orchard formula

Every real root gives the same 52-line count in the affine coordinate list.
The proposed 19-point upper bound plays no role in the argument.
-/

noncomputable section

open scoped Classical
open Finset

namespace Orchard.Nineteen

def configuration (t : ℝ) : Finset Point := univ.image (point t)

theorem card_configuration {t : ℝ} (ht : cubic t = 0) : (configuration t).card = 19 := by
  rw [configuration, card_image_of_injective _ (injective ht)]
  decide

theorem triples_configuration {t : ℝ} (ht : cubic t = 0) :
    triples (configuration t) = 52 := by
  have h := six_mul_triples_image (point t) (injective ht) marked (collinear_iff ht)
  rw [counted] at h
  unfold configuration
  omega

theorem no_high_lines {t : ℝ} (ht : cubic t = 0) : highLines (configuration t) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro l hl
  have hline : l ∈ lines (configuration t) := (mem_filter.mp hl).1
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hline
  obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hpq
  change p ∈ univ.image (point t) at hp
  change q ∈ univ.image (point t) at hq
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  obtain ⟨j, _, rfl⟩ := mem_image.mp hq
  have hij : i ≠ j := fun he => hne (congrArg (point t) he)
  have hc := (mem_highLines.mp hl).2
  have h : onLine (point t) i j = univ.filter fun k => marked i j k = true := by
    ext k
    simp only [onLine, mem_filter, collinear_iff ht]
  change 4 ≤ (pointsOn (configuration t) (line (point t i) (point t j))).card at hc
  rw [configuration, pointsOn_image, card_image_of_injective _ (injective ht), h] at hc
  exact (by decide : ¬ 4 ≤ 3) (hc.trans (at_most_three i j hij))

/-- A real affine set realizing 52 exact three-point lines. -/
theorem attainable52 : 52 ∈ attainable 19 := by
  obtain ⟨t, ht⟩ := exists_root
  exact ⟨configuration t, card_configuration ht, triples_configuration ht⟩

theorem formula19 : formula 19 = 51 := by decide

theorem not_maximum : ¬ Maximum 19 := by
  intro h
  have he : 52 ≤ formula 19 := h.2 attainable52
  rw [formula19] at he
  omega

/-- Every continuous threshold for the formula is at least 20. -/
theorem threshold_lower {N : ℕ} (h : ∀ n, N ≤ n → Maximum n) : 20 ≤ N := by
  by_contra hN
  exact not_maximum (h 19 (by omega))

end Orchard.Nineteen

#print axioms Orchard.Nineteen.no_high_lines
#print axioms Orchard.Nineteen.attainable52
#print axioms Orchard.Nineteen.not_maximum
#print axioms Orchard.Nineteen.threshold_lower
