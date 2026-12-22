import Orchard.SpectrumHull
import Orchard.SpectrumRows
import Orchard.SmallHoles

/-!
# A spectral coset from a finite defect relation

The local row test uses all labelled points as pivots. The tail test
selects light rows and refills the remaining originals in their hull.
In either case the missing-pair count and the holes refer to the same
retained subset.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ : G} {A C X : Finset G} {k d : ℕ} {D : Finset (G × G)}

structure SpectralCoset (κ : G) (A C : Finset G) (k d : ℕ) : Prop where
  closed : CompletionClosed κ C
  outside : (A \ C).card ≤ 1
  large : 60 ≤ (A ∩ C).card
  positive : 1 ≤ k + (A \ C).card
  separated : 3*(k + (A \ C).card) + 16 ≤ (A ∩ C).card
  spectral : OrchardSpectrum.Spectral (A ∩ C).card (C \ A).card d (missingPairs κ (A ∩ C)).card
  row_bound : 70*((missingPairs κ (A ∩ C)).card : ℤ) ≤ (A ∩ C).card *
    (70*(((A ∩ C).card : ℤ) - ((k : ℤ) + (A \ C).card) - 8) - 99*d)

theorem card_missingPairs_le_rows (hr : ∀ x ∈ A, (missingRow κ A x).card ≤ d) :
    (missingPairs κ A).card ≤ A.card*d := by
  rw [card_missingPairs_eq_sum]
  exact (sum_le_sum hr).trans_eq (by simp)

theorem SmoothBudget.spectral_local (h : SmoothBudget κ A k D)
    (hl : OrchardSpectrum.Local A.card k d)
    (hr : ∀ x ∈ A, (missingRow κ A x).card ≤ d) :
    SpectralCoset κ A (completionHull κ A) k d := by
  obtain ⟨hm, hk, hmk, hd, hcap⟩ := hl
  have hd' : 3*d < A.card := by omega
  obtain ⟨hs, hc⟩ := completionHull_closed hd' hr
  have he := spectral_of_hull hd' hr hs hr
  have hu := card_missingPairs_le_rows hr
  have hb := h.missingPairs_le
  unfold OrchardQuarter.cap at hcap
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [inter_eq_left.mpr hs, sdiff_eq_empty_iff_subset.mpr hs, card_empty,
      Nat.cast_zero, add_zero] <;> first | exact he | omega

/-- Cross pairs pay for the outliers before estimating the internal failures. -/
theorem SmoothBudget.spectral_cross_bound (h : SmoothBudget κ A k D)
    (hc : CompletionClosed κ C) (hk : 1 ≤ k) :
    let m := (A.card : ℤ)
    let u := ((A ∩ C).card : ℤ)
    let a := ((A \ C).card : ℤ)
    ((missingPairs κ (A ∩ C)).card : ℤ) + 2*(a*(m-2*a-k)) ≤ u*(k+1)+2*(m+k-4) := by
  intro m u a
  have hu : u = m-a := by
    have := card_sdiff_add_card_inter A C
    unfold u m a
    omega
  have hs := (hc.missingPairs_ge_cross A).trans h.missingPairs_le
  change ((missingPairs κ (A ∩ C)).card : ℤ) + 2*a*(u-a) ≤ m*(k+3)+2*k-8 at hs
  have hp := Int.mul_nonneg (show 0 ≤ a by unfold a; omega) (show 0 ≤ (k : ℤ)-1 by omega)
  rw [← sub_nonneg]
  convert Int.add_nonneg (sub_nonneg.mpr hs) hp using 1
  rw [hu]
  ring

/-- Pass to a set of pivots, then use the row bound in the original set. -/
theorem SmoothBudget.spectral_trim (h : SmoothBudget κ A k D) (hk : 1 ≤ k)
    (hm : 61 ≤ A.card) (hmk : 3*k+20 ≤ A.card)
    (hx : X ⊆ A) (hkd : k ≤ d)
    (hr : ∀ x ∈ X, (missingRow κ A x).card ≤ d)
    (hd : 3*(d + (A \ X).card) < X.card)
    (hd' : 99*(d : ℤ) ≤ 70*(A.card-2*(k : ℤ)-13)) :
    SpectralCoset κ A (completionHull κ X) k d := by
  obtain ⟨hc, hs, hf⟩ := spectral_refill hx hd hr
  let C := completionHull κ X
  have ha : (A \ C).card ≤ (A \ X).card := card_le_card (sdiff_subset_sdiff_right A hs)
  have he : (A \ C).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card hx
    exact h.spectral_outlier_le_one hc hmk (by omega)
  have hu : ((A ∩ C).card : ℤ) = (A.card : ℤ) - (A \ C).card := by
    have := card_sdiff_add_card_inter A C
    omega
  have hh := h.spectral_cross_bound hc hk
  change ((missingPairs κ (A ∩ C)).card : ℤ) +
    2*((A \ C).card * ((A.card : ℤ)-2*(A \ C).card-k)) ≤
      (A ∩ C).card * ((k : ℤ)+1)+2*(A.card+(k : ℤ)-4) at hh
  obtain ⟨hu', hl, hsep, hprice⟩ := OrchardSpectrum.trimmed
    (by omega : (1 : ℤ) ≤ k) (by omega) (by omega) (by omega) (by omega) hu
    (rfl : (k : ℤ) + (A \ C).card = _) hh hd'
  change SpectralCoset κ A C k d
  exact ⟨hc, he, by omega, by omega, by omega, hf, hprice⟩

/-- A single tail test with no enumeration over point sets. -/
theorem SmoothBudget.spectral_from_tail (h : SmoothBudget κ A k D) (hk : 1 ≤ k)
    (hm : 61 ≤ A.card) (hmk : 3*k+20 ≤ A.card) {p : ℕ}
    (hp : 16*((A.card : ℤ)+k-4) < p*(2*(A.card-3*(k : ℤ))-3*((p : ℤ)+1)))
    (hd : 99*((k : ℤ)+p) ≤ 70*(A.card-2*(k : ℤ)-13)) :
    ∃ (C : Finset G) (d : ℕ), SpectralCoset κ A C k d := by
  obtain ⟨t, _, hx, hd, h₁, hr⟩ := h.choose_light hp hd
  exact ⟨_, k+1+t, h.spectral_trim hk hm hmk hx (by omega) hr hd (by push_cast; exact h₁)⟩

theorem SmoothBudget.spectral_linear (h : SmoothBudget κ A k D)
    (hk : 1 ≤ k) (hl : 239*k+10200 ≤ 70*A.card) :
    OrchardQuarter.Region A.card k ∨ ∃ (C : Finset G) (d : ℕ), SpectralCoset κ A C k d := by
  rcases OrchardSpectrum.linear (m := A.card) (k := k) (by omega) (by omega) with
    hr | ⟨hm, hm', hp, hd⟩
  · exact .inl hr
  · exact .inr (h.spectral_from_tail hk (by omega) (by omega) (p := 92)
      (by norm_num; exact hp) (by norm_num; exact hd))

end Orchard

#print axioms Orchard.SmoothBudget.spectral_local
#print axioms Orchard.SmoothBudget.spectral_cross_bound
#print axioms Orchard.SmoothBudget.spectral_trim
#print axioms Orchard.SmoothBudget.spectral_from_tail
#print axioms Orchard.SmoothBudget.spectral_linear
