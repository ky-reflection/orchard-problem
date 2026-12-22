import Orchard.SpectrumArc

/-!
# Fourier estimates on a finite abelian group

Use the unnormalized character sums. Orthogonality counts equal pairs
and zero-residual triples. Removing the trivial character in both
identities gives a lower bound on the largest nontrivial coefficient.
-/

noncomputable section
open scoped ComplexConjugate Classical

namespace Orchard

open Finset

variable {G : Type*} [AddCommGroup G]

def characterSum (A : Finset G) (χ : AddChar G ℂ) : ℂ :=
  ∑ x ∈ A, χ x

@[simp] theorem characterSum_zero (A : Finset G) :
    characterSum A (0 : AddChar G ℂ) = (A.card : ℂ) := by simp [characterSum]

variable [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem characterSum_sq (A : Finset G) (χ : AddChar G ℂ) :
    ((‖characterSum A χ‖^2 : ℝ) : ℂ) = ∑ x ∈ A, ∑ y ∈ A, χ (x - y) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', characterSum, map_sum, sum_mul]
  simp only [mul_sum, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

omit [DecidableEq G] in
theorem characterSum_parseval (A : Finset G) :
    ∑ χ : AddChar G ℂ, ‖characterSum A χ‖^2 = (A.card : ℝ) * Fintype.card G := by
  classical
  have ht : ∑ χ : AddChar G ℂ, ((‖characterSum A χ‖^2 : ℝ) : ℂ) =
      (A.card : ℂ) * Fintype.card G := by
    simp_rw [characterSum_sq]
    rw [sum_comm]
    calc
      _ = ∑ _ ∈ A, (Fintype.card G : ℂ) := by
        apply sum_congr rfl
        intro x hx
        rw [sum_comm]
        simp [AddChar.sum_apply_eq_ite, sub_eq_zero, hx]
      _ = _ := by simp
  simpa only [Complex.re_sum, Complex.ofReal_re, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    using congrArg Complex.re ht

omit [Fintype G] [DecidableEq G] in
theorem characterSum_cube (κ : G) (A : Finset G) (χ : AddChar G ℂ) :
    χ (-κ) * (characterSum A χ)^3 =
      ∑ a ∈ A ×ˢ A, ∑ z ∈ A, χ (z - (κ - (a.1 + a.2))) := by
  rw [sum_product, characterSum, pow_succ, sq]
  simp only [sum_mul, mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  rw [show z - (κ - (x + y)) = -κ + (x + y + z) by abel]
  simp only [AddChar.map_add_eq_mul]
  ring

/-- Cubic moment, weighted by the target sum. The count includes repeated labels. -/
theorem characterSum_triples (κ : G) (A : Finset G) :
    ∑ χ : AddChar G ℂ, (χ (-κ) * (characterSum A χ)^3).re =
      (Fintype.card G : ℝ) * ((A.card : ℝ)^2 - (missingPairs κ A).card) := by
  let T := (A ×ˢ A).filter fun a => κ - (a.1 + a.2) ∈ A
  have ht : ∑ χ : AddChar G ℂ, χ (-κ) * (characterSum A χ)^3 =
      (T.card : ℂ) * Fintype.card G := by
    simp_rw [characterSum_cube]
    rw [sum_comm]
    calc
      _ = ∑ a ∈ A ×ˢ A, if κ - (a.1 + a.2) ∈ A then (Fintype.card G : ℂ) else 0 := by
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
        simp [AddChar.sum_apply_eq_ite, sub_eq_zero]
      _ = _ := by rw [← sum_filter]; simp [T]
  have hs : T.card + (missingPairs κ A).card = A.card * A.card := by
    rw [← card_product]
    exact card_filter_add_card_filter_not _
  have hcast : (T.card : ℝ) = (A.card : ℝ)^2 - (missingPairs κ A).card := by
    rw [eq_sub_iff_add_eq, sq]
    exact_mod_cast hs
  rw [← Complex.re_sum, ht, mul_comm (Fintype.card G : ℝ), ← hcast]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- A uniform bound on all nontrivial coefficients forces many failed completions. -/
theorem characterSum_defect_bound (κ : G) (A : Finset G) (c : ℝ)
    (hc : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖characterSum A χ‖ ≤ c) :
    (A.card : ℝ) * ((Fintype.card G : ℝ) - A.card) * (A.card - c) ≤
      (Fintype.card G : ℝ) * (missingPairs κ A).card := by
  let U : Finset (AddChar G ℂ) := univ.erase 0
  have hp : (∑ χ ∈ U, ‖characterSum A χ‖^2) + (A.card : ℝ)^2 =
      (A.card : ℝ) * Fintype.card G := by
    have h := sum_erase_add univ (fun χ : AddChar G ℂ => ‖characterSum A χ‖^2) (mem_univ 0)
    rw [characterSum_parseval] at h
    simpa only [U, characterSum_zero, Complex.norm_natCast] using h
  have ht : (∑ χ ∈ U, (χ (-κ) * (characterSum A χ)^3).re) + (A.card : ℝ)^3 =
      (Fintype.card G : ℝ) * ((A.card : ℝ)^2 - (missingPairs κ A).card) := by
    have h := sum_erase_add univ (fun χ : AddChar G ℂ =>
      (χ (-κ) * (characterSum A χ)^3).re) (mem_univ 0)
    rw [characterSum_triples] at h
    simpa only [U, characterSum_zero, AddChar.zero_apply, one_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re] using h
  have hl : (∑ χ ∈ U, (χ (-κ) * (characterSum A χ)^3).re) ≤
      c * ∑ χ ∈ U, ‖characterSum A χ‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro χ hχ
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, AddChar.norm_apply, one_mul, norm_pow, pow_succ']
    exact mul_le_mul_of_nonneg_right (hc χ (mem_erase.mp hχ).1) (sq_nonneg _)
  linarith only [congrArg (fun t => c * t) hp, ht, hl]

/-- When the set is nonempty and proper, the complement has positive size
and the maximum over nontrivial characters is attained. -/
theorem exists_large_character (κ : G) (A : Finset G) (ha : A.Nonempty)
    (hr : A.card < Fintype.card G) :
    ∃ χ : AddChar G ℂ, χ ≠ 0 ∧
      (A.card : ℝ) * ((Fintype.card G : ℝ) - A.card) * (A.card - ‖characterSum A χ‖) ≤
        (Fintype.card G : ℝ) * (missingPairs κ A).card := by
  let U : Finset (AddChar G ℂ) := univ.erase 0
  have hu : U.Nonempty := by
    have hh := ha.card_pos
    rw [← card_pos, show U.card = Fintype.card G - 1 by
      rw [show U = univ.erase 0 by rfl, card_erase_of_mem (mem_univ _), card_univ, AddChar.card_eq]]
    omega
  obtain ⟨χ, hχ, hmax⟩ := exists_max_image U (fun ψ => ‖characterSum A ψ‖) hu
  exact ⟨χ, (mem_erase.mp hχ).1, characterSum_defect_bound κ A _ fun ψ hψ =>
    hmax ψ (mem_erase.mpr ⟨hψ, mem_univ _⟩)⟩

end Orchard

#print axioms Orchard.characterSum_parseval
#print axioms Orchard.characterSum_triples
#print axioms Orchard.characterSum_defect_bound
#print axioms Orchard.exists_large_character
