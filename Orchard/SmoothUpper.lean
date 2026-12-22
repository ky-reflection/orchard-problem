import Orchard.SmoothOutside
import triples.orchard_uniform

/-!
# The all-smooth group bound

A set with at most `3m-8` failed completions lies within one outlier
and three holes of a complete coset. The deletion inequality and the
six-element fibres then bound all distinct unordered triples at `m ≥ 17`.
The group may be infinite. Fibre bounds are stated on arbitrary finite
subsets so that they apply to the restored coset as well.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {κ : G} {s C : Finset G}

/-- A small total deficit forces a complete coset close to the set. -/
theorem exists_smooth_coset (hm : 17 ≤ s.card)
    (hd : ((missingPairs κ s).card : ℤ) ≤ 3 * s.card - 8) :
    ∃ C : Finset G, CompletionClosed κ C ∧ (s \ C).card ≤ 1 ∧ (C \ s).card ≤ 3 := by
  have hm' : (17 : ℤ) ≤ s.card := by omega
  have hg (g : G) := OrchardLosses.smooth_gap _ _ hm'
    ((translation_product_le_missingPairs κ s g).trans hd)
  have ht : TranslationGap s 3 := by
    refine ⟨by omega, fun g hl => ?_⟩
    have := hg g
    omega
  obtain ⟨x, _, hx⟩ := exists_short_missingRow hd
  let C := shortCoset s 3 x
  have he : (s \ C).card * (s.card - 5) ≤ (missingPairs κ s).card := by
    apply card_missingPairs_ge_rows sdiff_subset
    intro y hy
    have hn := (mem_sdiff.mp hy).2
    have h₁ : ¬ (lostBy s (y - x)).card ≤ 3 := fun h =>
      hn ((mem_shortCoset ht.small).mpr h)
    have h₂ := card_lostBy_sub_le_rows κ s x y
    have h₃ := hg (y - x)
    omega
  have he' : ((s \ C).card : ℤ) * ((s.card : ℤ) - 5) ≤ 3 * s.card - 8 := by
    refine le_trans ?_ hd
    rw [show (s.card : ℤ) - 5 = ((s.card - 5 : ℕ) : ℤ) by omega]
    exact_mod_cast he
  obtain ⟨h₁, h₂⟩ := OrchardLosses.smooth_close _ _ hm' he'
  have hu : ((s ∩ C).card : ℤ) = (s.card : ℤ) - (s \ C).card := by
    have := card_sdiff_add_card_inter s C
    omega
  have hb : ((s ∩ C).card : ℤ) - (s \ C).card = (s.card : ℤ) - 2 * (s \ C).card := by
    omega
  have hc : CompletionClosed κ C := by
    by_contra hn
    have ha := ((ht.subAddClosed x).missingPairs_ge_of_not_closed hn s).trans hd
    change ((s ∩ C).card : ℤ) * (((s ∩ C).card : ℤ) - (s \ C).card) ≤ _ at ha
    rw [hb, hu] at ha
    exact (not_lt_of_ge ha) h₂
  have hcross := (hc.missingPairs_ge_cross s).trans hd
  rw [hb] at hcross
  have hout := OrchardLosses.smooth_outliers _ _ hm' h₁ (by omega)
  have hholes : ((s ∩ C).card : ℤ) * (C \ s).card ≤ (C.card : ℤ) * 3 := by
    exact_mod_cast ht.card_holes x
  have hC : (C.card : ℤ) = (s.card : ℤ) - (s \ C).card + (C \ s).card := by
    have h := card_sdiff_add_card_inter C s
    rw [inter_comm] at h
    omega
  rw [hu, hC] at hholes
  have hr := OrchardLosses.smooth_holes _ _ _ hm' hout hholes
  exact ⟨C, hc, by omega, by omega⟩

private theorem smooth_coset_arithmetic (m e r : ℤ) (hm : 17 ≤ m)
    (he : 0 ≤ e) (he' : e ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 3) :
    (m-e+r)*(m-e+r) - 3*(m-e+r) + 6 - 3*r*(m-e-5) ≤ m*(m-3) + 6 := by
  have hs : -4 ≤ (2*e+r)*(m-e)+e*e-r*r-3*e-12*r-4 := by
    by_cases h : r = 0
    · subst r
      rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> omega
    · have := OrchardLosses.smooth_delete m e r hm he he' (by omega) hr'
      omega
  rw [show (m-e+r)*(m-e+r) - 3*(m-e+r) + 6 - 3*r*(m-e-5) =
    m*(m-3) + 2 - ((2*e+r)*(m-e)+e*e-r*r-3*e-12*r-4) by ring]
  omega

/-- The near-coset step needs fibre bounds only on the particular restored set. -/
theorem CompletionClosed.card_completionPairs_near_le
    (hc : CompletionClosed κ C) (hm : 17 ≤ s.card)
    (he : (s \ C).card ≤ 1) (hr : (C \ s).card ≤ 3)
    (h₂ : ∀ t : G, (C.filter fun y => (2 : ℕ) • y = t).card ≤ 4)
    (h₃ : (flexes κ C).card ≤ 3) :
    (completionPairs κ s).card ≤ 6 * formula s.card := by
  have h := hc.card_completionPairs_deleted_le (u := s ∩ C) inter_subset_right h₂ h₃
  rw [hc.completionPairs_inter_eq he, sdiff_inter_self_right] at h
  have hu : ((s ∩ C).card : ℤ) = (s.card : ℤ) - (s \ C).card := by
    have := card_sdiff_add_card_inter s C
    omega
  have hC : (C.card : ℤ) = (s.card : ℤ) - (s \ C).card + (C \ s).card := by
    have ht := card_sdiff_add_card_inter C s
    rw [inter_comm] at ht
    omega
  rw [hC, hu] at h
  have ha := h.trans (smooth_coset_arithmetic _ _ _ (by omega) (by omega) (by omega)
    (by omega) (by omega))
  have hf := int_formula s.card
  have ht := card_completionPairs_eq_six κ s
  omega

/-- The all-smooth bound for ordered pairs in an arbitrary additive abelian group. -/
theorem smooth_completionPairs_le (κ : G) (s : Finset G) (hm : 17 ≤ s.card)
    (h₂ : ∀ T : Finset G, ∀ t : G, (T.filter fun y => (2 : ℕ) • y = t).card ≤ 4)
    (h₃ : ∀ T : Finset G, (flexes κ T).card ≤ 3) :
    (completionPairs κ s).card ≤ 6 * formula s.card := by
  by_contra! hv
  obtain ⟨C, hc, he, hr⟩ := exists_smooth_coset hm (card_missingPairs_of_violation hv)
  exact (not_lt_of_ge (hc.card_completionPairs_near_le hm he hr (h₂ C) (h₃ C))) hv

/-- The unordered triple count in the same setting. -/
theorem smooth_completionTriples_le (κ : G) (s : Finset G) (hm : 17 ≤ s.card)
    (h₂ : ∀ T : Finset G, ∀ t : G, (T.filter fun y => (2 : ℕ) • y = t).card ≤ 4)
    (h₃ : ∀ T : Finset G, (flexes κ T).card ≤ 3) :
    (completionTriples κ s).card ≤ formula s.card := by
  have h := smooth_completionPairs_le κ s hm h₂ h₃
  rw [card_completionPairs_eq_six] at h
  omega

end Orchard

#print axioms Orchard.exists_smooth_coset
#print axioms Orchard.CompletionClosed.card_completionPairs_near_le
#print axioms Orchard.smooth_completionPairs_le
#print axioms Orchard.smooth_completionTriples_le
