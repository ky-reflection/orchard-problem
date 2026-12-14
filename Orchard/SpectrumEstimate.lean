import Orchard.SpectrumFourier
import triples.orchard_spectrum

/-!
# Reflection estimates for Fourier coefficients

The sum over a set and the sum over its reflection agree on their
intersection. Their difference has norm at most twice the row deficit.
A semicircle obstruction at one pivot then bounds each nontrivial
coefficient, yielding the integer inequality used by the spectrum test.
-/

noncomputable section
open scoped ComplexConjugate

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ : G} {A B : Finset G} {b d : ℕ}

section Finite
variable [Finite G]

theorem characterSum_reflection (κ x : G) (B : Finset G) (χ : AddChar G ℂ) :
    ‖characterSum B χ - χ (κ - x) * conj (characterSum B χ)‖ ≤
      2 * ((missingRow κ B x).card : ℝ) := by
  let R := fun y => κ - (x + y)
  let T := B.filter fun y => R y ∈ B
  let L := missingRow κ B x
  have hi (y : G) : R (R y) = y := by unfold R; abel
  have he : χ (κ - x) * conj (characterSum B χ) = ∑ y ∈ B, χ (R y) := by
    rw [characterSum, map_sum, mul_sum]
    apply sum_congr rfl
    intro y _
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
      show κ - x + -y = R y by unfold R; abel]
  have hs (f : G → ℂ) : ∑ y ∈ T, f y + ∑ y ∈ L, f y = ∑ y ∈ B, f y :=
    sum_filter_add_sum_filter_not B (fun y => R y ∈ B) f
  have ht : ∑ y ∈ T, χ (R y) = ∑ y ∈ T, χ y := by
    have hm (y : G) (hy : y ∈ T) : R y ∈ T := by
      obtain ⟨hy, hr⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hr, by rwa [hi]⟩
    exact sum_bij (fun y _ => R y) hm (fun _ _ _ _ h => Function.Involutive.injective hi h)
      (fun y hy => ⟨R y, hm y hy, hi y⟩) (fun _ _ => rfl)
  rw [he, characterSum, ← hs χ, ← hs (fun y => χ (R y)), ht, add_sub_add_left_eq_sub]
  have hn (f : G → G) : ‖∑ y ∈ L, χ (f y)‖ ≤ (L.card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp
  exact (norm_sub_le _ _).trans ((add_le_add (hn id) (hn R)).trans_eq (two_mul _).symm)

/-- A nonconstant character on the pivot set has a small sum over the
refilled set. The cost `d` is measured after refilling. -/
theorem characterSum_sq_le (hd : 3*b < A.card)
    (ha : ∀ x ∈ A, (missingRow κ A x).card ≤ b)
    (hb : ∀ x ∈ A, (missingRow κ B x).card ≤ d)
    (χ : AddChar G ℂ) (hne : ∃ x ∈ A, ∃ y ∈ A, χ x ≠ χ y) :
    ‖characterSum B χ‖^2 ≤ 2 * (d : ℝ)^2 := by
  let S := characterSum B χ
  obtain ⟨x, hx, hp⟩ := exists_nonpos_character hd ha χ hne (χ (-κ) * S^2)
  let T := χ (κ - x) * conj S
  have hn : ‖T‖ = ‖S‖ := by simp [T]
  have he : S * conj T = χ x * (χ (-κ) * S^2) := by
    rw [show T = χ (κ - x) * conj S by rfl, map_mul, starRingEnd_self_apply, ← AddChar.map_neg_eq_conj,
      neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  have hlo : 2 * ‖S‖^2 ≤ ‖S - T‖^2 := by
    rw [Complex.sq_norm (S-T), Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hn, he]
    linarith
  have hhi : ‖S-T‖ ≤ 2 * (d : ℝ) :=
    (characterSum_reflection κ x B χ).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hb x hx) (by positivity))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hhi 2
  change ‖S‖^2 ≤ 2 * (d : ℝ)^2
  linarith

theorem characterSum_le (hd : 3*b < A.card)
    (ha : ∀ x ∈ A, (missingRow κ A x).card ≤ b)
    (hb : ∀ x ∈ A, (missingRow κ B x).card ≤ d)
    (χ : AddChar G ℂ) (hne : ∃ x ∈ A, ∃ y ∈ A, χ x ≠ χ y) :
    70 * ‖characterSum B χ‖ ≤ 99 * (d : ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [characterSum_sq_le hd ha hb χ hne, sq_nonneg (d : ℝ)]

end Finite

omit [DecidableEq G] in
/-- If every element arises as a completion, a character constant on
the pivot set must be the trivial character. -/
theorem nonconstant_of_completions
    (hfull : ∀ z : G, ∃ x ∈ A, ∃ y ∈ A, κ - (x + y) = z)
    (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
    ∃ x ∈ A, ∃ y ∈ A, χ x ≠ χ y := by
  by_contra! hn
  apply hχ
  ext z
  obtain ⟨x, hx, y, hy, hz⟩ := hfull z
  obtain ⟨v, hv, w, hw, h₀⟩ := hfull 0
  rw [← hz, AddChar.zero_apply, ← χ.map_zero_eq_one, ← h₀, AddChar.map_sub_eq_div,
    AddChar.map_sub_eq_div, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
    hn x hx v hv, hn y hy w hw]

/-- The spectral inequality in a finite group, with both row counts
computed from the two input sets. -/
theorem spectral_of_completions [Fintype G]
    (hd : 3*b < A.card) (ha : ∀ x ∈ A, (missingRow κ A x).card ≤ b)
    (hb : ∀ x ∈ A, (missingRow κ B x).card ≤ d)
    (hfull : ∀ z : G, ∃ x ∈ A, ∃ y ∈ A, κ - (x + y) = z) :
    OrchardSpectrum.Spectral B.card (Fintype.card G - B.card : ℕ) d (missingPairs κ B).card := by
  have hc (χ : AddChar G ℂ) (hχ : χ ≠ 0) : ‖characterSum B χ‖ ≤ 99 * (d : ℝ) / 70 := by
    have ht := characterSum_le hd ha hb χ (nonconstant_of_completions hfull χ hχ)
    linarith
  have h := characterSum_defect_bound κ B _ hc
  unfold OrchardSpectrum.Spectral
  apply (Int.cast_le (R := ℝ)).mp
  push_cast
  rw [Nat.cast_sub (card_le_univ B)]
  linarith only [h]

end Orchard

#print axioms Orchard.characterSum_reflection
#print axioms Orchard.characterSum_sq_le
#print axioms Orchard.characterSum_le
#print axioms Orchard.nonconstant_of_completions
#print axioms Orchard.spectral_of_completions
