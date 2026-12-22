import Orchard.SpectrumBudget
import Orchard.QuarterUpper

/-!
# Restored chords in the spectral range

The character estimate controls the large root of the hole inequality.
The real inputs concern triples with two retained members and ordinary
lines after restoration. The internal defect count is fixed by the
original relation restricted to those retained members.
-/

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ : G} {A C : Finset G} {k d ans : ℕ} {D : Finset (G × G)}

/-- The geometric counts are `H` triples with exactly two retained members,
`q` of them through restored holes, and `t` ordinary lines after restoration.
The estimate on ordinary lines uses the global defect bound `n-4`. -/
def SpectrumCounts (κ : G) (A C : Finset G) (k : ℕ) (D : Finset (G × G)) : Prop :=
  let B := A ∩ C
  let u := B.card
  let r := (C \ A).card
  let l := k + (A \ C).card
  let g := (D ∩ (B ×ˢ B)).card
  ∃ H q t : ℕ,
    u*(u-1) ≤ (completionPairs κ B).card + 2*H + g ∧
    H + (flexes κ B).card ≤ q + (tangentPoints κ B).card ∧
    2*t + g + 2*q + 8 ≤ 2*(A.card+k) + 2*C.card + 2*(r*l) ∧ 3+q ≤ t

theorem SmoothBudget.spectrum_restore (h : SmoothBudget κ A k D)
    (hs : SpectrumCounts κ A C k D) :
    let B := A ∩ C
    let u := (B.card : ℤ)
    let r := ((C \ A).card : ℤ)
    let l := (k : ℤ) + (A \ C).card
    ((missingPairs κ B).card : ℤ) + (tangentPoints κ B).card ≤ 4*u+2*l-11+(l+1)*r := by
  intro B u r l
  obtain ⟨H, q, t, hH, hq, ht, hm⟩ := hs
  let g := (D ∩ (B ×ˢ B)).card
  have hg : g ≤ D.card := card_le_card inter_subset_left
  have hn : (A.card : ℤ) + k = u + l := by
    have := card_sdiff_add_card_inter A C
    unfold u B l
    omega
  have hc : (C.card : ℤ) = u + r := by
    have hy := card_sdiff_add_card_inter C A
    rw [inter_comm] at hy
    unfold u r B
    omega
  have hb := card_missingPairs_identity κ B
  have hB := card_completionPairs_eq_six κ B
  have he := h.card
  change B.card*(B.card-1) ≤ (completionPairs κ B).card + 2*H + g at hH
  have h₁ := Int.ofNat_le.mpr hH
  rw [Nat.mul_sub_one, Int.ofNat_sub (Nat.le_mul_self _), Nat.cast_mul] at h₁
  have h₂ := Int.ofNat_le.mpr ht
  push_cast at h₂
  change 2*(t : ℤ) + g + 2*q + 8 ≤ 2*((A.card : ℤ)+k) + 2*C.card + 2*(r*l) at h₂
  change H + (flexes κ B).card ≤ q + (tangentPoints κ B).card at hq
  apply OrchardSpectrum.restore_bound
    (b := (completionTriples κ B).card) (f := (flexes κ B).card)
    (g := g) (e := (A.card : ℤ)+k-4) (H := H) (q := q) (t := t)
  · unfold u
    omega
  · unfold u
    rw [mul_sub_one]
    omega
  · omega
  · omega
  · omega
  · omega
  · omega

/-- Combining the coefficient estimate and the row budget forces at least
`l+8` failed ordered pairs per hole on average. -/
theorem SpectralCoset.hole_deficit (h : SpectralCoset κ A C k d) :
    ((k : ℤ) + (A \ C).card + 8) * (C \ A).card ≤ ((missingPairs κ (A ∩ C)).card : ℤ) := by
  let u := ((A ∩ C).card : ℤ)
  let r := ((C \ A).card : ℤ)
  let l := (k : ℤ) + (A \ C).card
  let m := ((missingPairs κ (A ∩ C)).card : ℤ)
  have hs : u*r*(70*u-99*d) ≤ (70*m)*(u+r) := h.spectral
  have hd : 70*m ≤ u*(70*(u-l-8)-99*d) := h.row_bound
  have hr := mul_le_mul_of_nonneg_right hd (show 0 ≤ r by unfold r; omega)
  have hu : 0 < 70*u := by have := h.large; unfold u; omega
  change (l+8)*r ≤ m
  apply Int.le_of_mul_le_mul_left _ hu
  linarith only [hs, hr]

theorem SpectralCoset.holes_le_seven (h : SpectralCoset κ A C k d)
    (hb : SmoothBudget κ A k D) (hs : SpectrumCounts κ A C k D) : (C \ A).card ≤ 7 := by
  have hc := (hb.hole_inequalities h.closed).1
  have hr := hb.spectrum_restore hs
  dsimp only at hr
  have hk := h.separated
  have ht := OrchardSpectrum.tiny (by omega) (by omega) h.hole_deficit hc
  omega

theorem SpectralCoset.capacity_lt (h : SpectralCoset κ A C k d)
    (hb : SmoothBudget κ A k D) (hs : SpectrumCounts κ A C k D)
    (h₂ : ∀ T : Finset G, ∀ t : G, (T.filter fun y => (2 : ℕ) • y = t).card ≤ 4)
    (h₃ : ∀ T : Finset G, (flexes κ T).card ≤ 3) :
    (completionPairs κ (A ∩ C)).card + 6*k*(6+(C \ A).card) +
      3*(k+(A \ C).card)*(k+(A \ C).card-1) < 6 * formula (A.card+k) := by
  have hr := h.holes_le_seven hb hs
  have hu := h.large
  have hl := h.positive
  have hk := h.separated
  have hi := OrchardSpectrum.finish (u := (A ∩ C).card) (l := (k : ℤ) + (A \ C).card)
    (r := (C \ A).card) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hm := h.closed.capacity_margin A k (h₂ C) (h₃ C)
  dsimp only at hm
  have hp := Int.mul_nonneg (show (0 : ℤ) ≤ (A \ C).card by omega)
    (show (0 : ℤ) ≤ 6*(C \ A).card+36 by omega)
  unfold OrchardQuarter.insert at hi
  have hz : 0 < (2*((k : ℤ)+(A \ C).card)+(C \ A).card)*(A ∩ C).card -
      2*((k : ℤ)+(A \ C).card)*((k : ℤ)+(A \ C).card) - (C \ A).card*((C \ A).card : ℤ) -
      6*k*((C \ A).card : ℤ) - 36*k - 12*(C \ A).card - 4 := by
    linarith only [hi, hp]
  omega

/-- Combine the two size tests with the real reinsertion and restoration counts. -/
theorem SmoothBudget.spectrum_linear_upper (h : SmoothBudget κ A k D)
    (hk : 1 ≤ k) (hl : 239*k+10200 ≤ 70*A.card)
    (h₂ : ∀ T : Finset G, ∀ t : G, (T.filter fun y => (2 : ℕ) • y = t).card ≤ 4)
    (h₃ : ∀ T : Finset G, (flexes κ T).card ≤ 3)
    (hi : ∀ C, CompletionClosed κ C → (A \ C).card ≤ 2 →
      6*ans ≤ (completionPairs κ (A ∩ C)).card + 6*k*(6+(C \ A).card) +
        3*(k+(A \ C).card)*(k+(A \ C).card-1))
    (ha : ∀ C, CompletionClosed κ C → (A \ C).card ≤ 2 → 12 ≤ k + (A \ C).card →
      RestoredCounts κ A C k ans)
    (hs : ∀ C, CompletionClosed κ C → (A \ C).card ≤ 1 → SpectrumCounts κ A C k D) :
    ans ≤ formula (A.card+k) := by
  rcases h.spectral_linear hk hl with hr | ⟨C, d, hc⟩
  · exact h.quarter_upper hr h₂ h₃ (fun C hx he _ => hi C hx he) ha
  · have hp := hc.capacity_lt h (hs C hc.closed hc.outside) h₂ h₃
    have ht := hi C hc.closed (hc.outside.trans (by decide))
    omega

end Orchard

#print axioms Orchard.SmoothBudget.spectrum_restore
#print axioms Orchard.SpectralCoset.hole_deficit
#print axioms Orchard.SpectralCoset.holes_le_seven
#print axioms Orchard.SpectralCoset.capacity_lt
#print axioms Orchard.SmoothBudget.spectrum_linear_upper
