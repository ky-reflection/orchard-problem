import Orchard.ArcSpectrum

/-!
# From reflected sums to the sine bound on every retained label

The argument is taken on the principal branch. The half-angle sine is
nonnegative after taking absolute values. No choice of orientation of
the real cubic enters this calculation.
-/

noncomputable section
open scoped ComplexConjugate

namespace Orchard

open Finset Real

variable {G : Type*} [AddCommGroup G] {κ x y z t : G} {U P : Finset G}
  {f : G → ℂ} {τ : ℂ} {r : ℤ}

/-- The common complex factor in all the arguments. -/
def arcFactor (U : Finset G) (f : G → ℂ) (τ : ℂ) := conj τ * (∑ a ∈ U, f a)^2

def arcArg (U : Finset G) (f : G → ℂ) (τ : ℂ) (a : G) :=
  (f a * arcFactor U f τ).arg

namespace ArcLabel

theorem factor_ne (h : ArcLabel κ U P r f τ) (hr : 0 < r) : arcFactor U f τ ≠ 0 := by
  have hp : 0 < ‖∑ a ∈ U, f a‖ := by
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    linarith only [h.modulus, hr']
  apply norm_pos_iff.mp
  rw [arcFactor, norm_mul, RCLike.norm_conj, h.target, one_mul, norm_pow]
  exact pow_pos hp _

theorem args_ne (h : ArcLabel κ U P r f τ) (hr : 0 < r) :
    ∃ a ∈ P, ∃ b ∈ P, arcArg U f τ a ≠ arcArg U f τ b := by
  obtain ⟨a, ha, b, hb, hne⟩ := h.nonconstant
  refine ⟨a, ha, b, hb, fun he => hne (mul_right_cancel₀ (h.factor_ne hr) ?_)⟩
  exact Complex.ext_norm_arg (by rw [norm_mul, norm_mul, h.unit, h.unit]) he

/-- Equal differences have equal cosines, without a branch-cut convention. -/
theorem cos_sub (h : ArcLabel κ U P r f τ) (hr : 0 < r)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (ht : t ∈ U) (he : x-y = z-t) :
    Real.cos (arcArg U f τ x - arcArg U f τ y) =
      Real.cos (arcArg U f τ z - arcArg U f τ t) := by
  let W := arcFactor U f τ
  have hmul := h.pairs x hx t ht z hz y hy (sub_eq_sub_iff_add_eq_add.mp he)
  have ha (a : G) : ‖f a * W‖ = ‖W‖ := by rw [norm_mul, h.unit, one_mul]
  have hd : ‖f x * W - f y * W‖ = ‖f z * W - f t * W‖ := by
    rw [← one_mul ‖f x * W - f y * W‖, ← h.unit t, ← norm_mul,
      ← one_mul ‖f z * W - f t * W‖, ← h.unit y, ← norm_mul]
    rw [show f t * (f x * W - f y * W) = f y * (f z * W - f t * W) by
      linear_combination W * hmul]
  have hp : 0 < ‖W‖ := norm_pos_iff.mpr (h.factor_ne hr)
  have he' := congrArg (fun v : ℝ => v^2) hd
  rw [Complex.norm_sub_sq_eq_norm_sq_add_norm_sq_sub,
    Complex.norm_sub_sq_eq_norm_sq_add_norm_sq_sub, ha, ha, ha, ha] at he'
  apply mul_left_cancel₀ (show 2 * ‖W‖ * ‖W‖ ≠ 0 by positivity)
  exact sub_right_inj.mp he'

private theorem conj_cancel (h : ArcLabel κ U P r f τ) (a : G) : f a * conj (f a) = 1 := by
  rw [Complex.mul_conj', h.unit]
  simp

variable [DecidableEq G]

/-- On successful partners reflection merely permutes the summands. -/
theorem reflection (h : ArcLabel κ U P r f τ) (hx : x ∈ U) :
    let S := ∑ a ∈ U, f a
    ‖S - τ * conj (f x) * conj S‖ ≤ 2 * ((missingRow κ U x).card : ℝ) := by
  intro S
  let R := fun y => κ - (x+y)
  let B := U.filter fun y => R y ∈ U
  let L := missingRow κ U x
  let F := fun y => τ * conj (f x) * conj (f y)
  have hi (y : G) : R (R y) = y := by unfold R; abel
  have hb (y : G) (hy : y ∈ B) : R y ∈ B := by
    obtain ⟨hy, hR⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hR, by rwa [hi]⟩
  have he (y : G) (hy : y ∈ B) : F y = f (R y) := by
    obtain ⟨hy, hR⟩ := mem_filter.mp hy
    unfold F
    rw [← h.triple x hx y hy (R y) hR (by unfold R; abel),
      show f x * f y * f (R y) * conj (f x) * conj (f y) =
        (f x * conj (f x)) * (f y * conj (f y)) * f (R y) by ring,
      h.conj_cancel, h.conj_cancel, one_mul, one_mul]
  have ht : ∑ y ∈ B, F y = ∑ y ∈ B, f y :=
    sum_bij (fun y _ => R y) hb (fun _ _ _ _ e => Function.Involutive.injective hi e)
      (fun y hy => ⟨R y, hb y hy, hi y⟩) he
  have hs (g : G → ℂ) : ∑ y ∈ B, g y + ∑ y ∈ L, g y = ∑ y ∈ U, g y :=
    sum_filter_add_sum_filter_not U (fun y => R y ∈ U) g
  have hf : τ * conj (f x) * conj S = ∑ y ∈ U, F y := by
    unfold F S
    rw [map_sum, mul_sum]
  have hn (g : G → ℂ) (hg : ∀ y, ‖g y‖ = 1) : ‖∑ y ∈ L, g y‖ ≤ (L.card : ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp [hg])
  have hF (y : G) : ‖F y‖ = 1 := by simp [F, h.target, h.unit]
  rw [hf, ← hs F, ht]
  change ‖(∑ y ∈ U, f y) - _‖ ≤ _
  rw [← hs f, add_sub_add_left_eq_sub]
  exact (norm_sub_le _ _).trans ((add_le_add (hn f h.unit) (hn F hF)).trans_eq (two_mul _).symm)

theorem sine_bound (h : ArcLabel κ U P r f τ) (hx : x ∈ U) :
    (r : ℝ) * Real.sin (|arcArg U f τ x| / 2) ≤ 3 * (missingRow κ U x).card := by
  let S := ∑ a ∈ U, f a
  let T := τ * conj (f x) * conj S
  let Z := f x * arcFactor U f τ
  have hn : ‖T‖ = ‖S‖ := by simp [T, h.target, h.unit]
  have hz : ‖Z‖ = ‖S‖^2 := by simp [Z, arcFactor, S, h.target, h.unit]
  have he : S * conj T = Z := by
    unfold T Z arcFactor
    rw [map_mul, map_mul, starRingEnd_self_apply, starRingEnd_self_apply]
    unfold S
    ring
  have hc : ‖S‖^2 * Real.cos Z.arg = Z.re := hz ▸ Complex.norm_mul_cos_arg Z
  have hs : ‖S - T‖^2 = (2 * ‖S‖ * Real.sin (|Z.arg| / 2))^2 := by
    rw [Complex.sq_norm (S-T), Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hn, he, ← hc, mul_pow, Real.sin_sq_eq_half_sub,
      mul_div_cancel₀ _ two_ne_zero, Real.cos_abs]
    ring
  have hb : 2 * ‖S‖ * Real.sin (|Z.arg| / 2) ≤ 2 * ((missingRow κ U x).card : ℝ) :=
    (le_of_sq_le_sq hs.ge (norm_nonneg _)).trans (h.reflection hx)
  have hp : 0 ≤ Real.sin (|Z.arg| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Complex.abs_arg_le_pi Z, pi_pos])
  change (r : ℝ) * Real.sin (|Z.arg| / 2) ≤ _
  have hm : (r : ℝ) ≤ 3 * ‖S‖ := h.modulus
  linarith only [hb, mul_le_mul_of_nonneg_right hm hp]

theorem arg_le (h : ArcLabel κ U P r f τ) (hr : 0 < r) (hx : x ∈ U)
    {b : ℝ} (hb : ((missingRow κ U x).card : ℝ) ≤ b) :
    |arcArg U f τ x| ≤ 2 * Real.arcsin (3*b/r) := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast hr
  have ht : |arcArg U f τ x|/2 ∈ Set.Ioc (-(π/2)) (π/2) :=
    ⟨by linarith [abs_nonneg (arcArg U f τ x), pi_pos],
      by unfold arcArg; linarith [Complex.abs_arg_le_pi (f x * arcFactor U f τ)]⟩
  have hs := (Real.le_arcsin_iff_sin_le' ht).mpr
    (show Real.sin (|arcArg U f τ x|/2) ≤ 3*b/r from (le_div_iff₀ hp).mpr
      (by linarith only [h.sine_bound hx, hb]))
  linarith

end ArcLabel
end Orchard

#print axioms Orchard.ArcLabel.args_ne
#print axioms Orchard.ArcLabel.cos_sub
#print axioms Orchard.ArcLabel.reflection
#print axioms Orchard.ArcLabel.sine_bound
#print axioms Orchard.ArcLabel.arg_le
