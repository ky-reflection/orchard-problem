import research.phase86.GPTotal

/-! Scaling the finite GP estimate to the k³ radius used by Bridge.lean.
    There is no dependence on k or on the point set in gpConstant. -/
namespace OrchardAudit86.GP
open Finset
noncomputable section

def gpConstant (D : ℕ) (K : ℝ) : ℕ :=
  ⌈max (Real.sqrt ((2*K)^3)) (2*depthFactor D*(K+1))⌉₊

theorem scale_sqrt {K M n k : ℝ} (hK : 0 ≤ K) (hn : 0 ≤ n) (h : k^2*M ≤ n) :
    k * Real.sqrt (M*(2*(K*n))^3) ≤ Real.sqrt ((2*K)^3)*n^2 := by
  by_cases hm : 0 ≤ M
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow k _ 2,mul_pow (Real.sqrt _) _ 2,Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
    calc
      _ = k^2*M*(2*(K*n))^3 := by ring
      _ ≤ n*(2*(K*n))^3 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  · have h' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hm)
      (show 0 ≤ (2*(K*n))^3 by positivity)
    rw [Real.sqrt_eq_zero_of_nonpos h',mul_zero]
    positivity

theorem bridge_numeric {D n k M v : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hk : 1 ≤ k) (hM : k^2*M ≤ n)
    (hv : (v : ℝ) ≤ Real.sqrt ((M : ℝ)*(2*(K*n))^3) +
      2 * (depthFactor D * ((K+1)*(n:ℝ)^2)) / ((k:ℝ)^3)^((1:ℝ)/3)) :
    k * v ≤ 2 * gpConstant D K * n^2 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hm : (k:ℝ)^2 * M ≤ n := by exact_mod_cast hM
  have he : ((k:ℝ)^3)^((1:ℝ)/3) = k := by
    rw [← Real.rpow_natCast_mul hk'.le]
    norm_num
  rw [he] at hv
  have hc := Nat.le_ceil (max (Real.sqrt ((2*K)^3)) (2*depthFactor D*(K+1)))
  have hc₁ := (le_max_left _ _).trans hc
  have hc₂ := (le_max_right _ _).trans hc
  have h₁ := (scale_sqrt hK hn hm).trans
    (mul_le_mul_of_nonneg_right hc₁ (sq_nonneg _))
  have h₂ := mul_le_mul_of_nonneg_right hc₂ (sq_nonneg (n:ℝ))
  have h₃ := mul_le_mul_of_nonneg_left hv hk'.le
  rw [mul_add,mul_div_cancel₀ _ hk'.ne'] at h₃
  have h₄ : (k:ℝ)*v ≤ 2*(gpConstant D K : ℝ)*(n:ℝ)^2 := by
    unfold gpConstant
    linarith only [h₁,h₂,h₃]
  exact_mod_cast h₄

variable {C P T : Type*} [DecidableEq P]

theorem bound_k (S : Finset C) (d : C → ℝ) (D : ℕ) {n k M : ℕ} {K : ℝ}
    (hk : 1 ≤ k) (hK : 0 ≤ K) (hM : k^2*M ≤ n)
    (hd : ∀ x ∈ S, (k:ℝ)^3 ≤ d x)
    (big : PoleTable C P T) (hb : big.Valid (thick S d n) M)
    (hw : (big.tickets.card : ℝ) ≤ K*n)
    (hs : ∀ j, (thin S d n ((k:ℝ)^3) j).Nonempty →
      ∃ (q : Timeline T) (e : Timeline.Events C) (g : PoleTable C P T),
        SmallLayer (thin S d n ((k:ℝ)^3) j) q e g D n K (scale ((k:ℝ)^3) j)) :
    k * S.card ≤ 2 * gpConstant D K * n^2 :=
  bridge_numeric hK hk hM (global_bound S d D
    (one_le_pow₀ (by exact_mod_cast hk)) hK (Nat.cast_nonneg M) hd big hb hw hs)

#print axioms scale_sqrt
#print axioms bridge_numeric
#print axioms bound_k
end
end OrchardAudit86.GP
