import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Orchard.PencilRatio
import Mathlib.Tactic.LinearCombination

noncomputable section
open Polynomial
namespace Orchard.PencilProfile
variable (p : PencilProfile)

abbrev baseMap := algebraMap ℝ[X] (RatFunc ℝ)
def cubic : Polynomial (RatFunc ℝ) :=
  X^3 - 3*C (baseMap p.P)*X + C (baseMap p.Q)

theorem poly_free (a : ℝ[X]) : a^3 - 3*p.P*a + p.Q ≠ 0 := by
  by_cases small : a.natDegree ≤ 1
  · exact p.free a small
  intro h
  have eq : a^3 = 3*p.P*a - p.Q := by linear_combination h
  have b : (3*p.P).natDegree ≤ 2 :=
    (show (3*p.P).natDegree ≤ p.P.natDegree by simpa only [map_ofNat] using natDegree_C_mul_le (3:ℝ) p.P).trans p.degreeP
  have u := natDegree_sub_le (3*p.P*a) p.Q
  rw [← eq,natDegree_pow] at u
  have := natDegree_mul_le_of_le b (le_refl a.natDegree)
  have := p.degreeQ
  omega

theorem rat_free (x : RatFunc ℝ) : ¬ p.cubic.IsRoot x := by
  intro h
  rw [IsRoot.def,cubic,eval_add,eval_sub,eval_mul,eval_mul,eval_pow,eval_X,eval_C,eval_C,
    eval_ofNat] at h
  let a := x.num
  let b := x.denom
  have inj := IsFractionRing.injective ℝ[X] (RatFunc ℝ)
  have bn : baseMap b ≠ 0 := (map_ne_zero_iff _ inj).mpr x.denom_ne_zero
  have xb : baseMap a = x * baseMap b := (div_eq_iff bn).mp x.num_div_denom
  have e : a^3 - 3*p.P*a*b^2 + p.Q*b^3 = 0 := by
    apply inj
    change baseMap _ = baseMap _
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,xb]
    linear_combination (baseMap b)^3*h
  have dv : b ∣ a^3 := by
    refine ⟨3*p.P*a*b - p.Q*b^2,?_⟩
    linear_combination e
  obtain ⟨u,hu⟩ := (show IsCoprime b (a^3) from x.isCoprime_num_denom.symm.pow_right).dvd_of_dvd_mul_left
    (show b ∣ a^3 * 1 by rwa [mul_one])
  have eq : baseMap (a*u) = x := by
    apply mul_right_cancel₀ bn
    rw [← xb,← map_mul,show a*u*b = a by rw [mul_assoc,mul_comm u,← hu,mul_one]]
  apply p.poly_free (a*u)
  apply inj
  change baseMap _ = baseMap _
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,eq]
  exact h

theorem irreducible_cubic : Irreducible p.cubic := by
  apply irreducible_of_degree_le_three_of_not_isRoot _ p.rat_free
  have e : p.cubic = X^3 + (C (baseMap p.Q) - C (3*baseMap p.P)*X) := by
    rw [cubic,map_mul,map_ofNat]; ring
  have l : (C (baseMap p.Q) - C (3*baseMap p.P)*X).natDegree < (X^3 : (RatFunc ℝ)[X]).natDegree := by
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    have b := natDegree_C_mul_le (3*baseMap p.P) X
    simp only [natDegree_X,natDegree_X_pow,natDegree_C] at b ⊢
    omega
  rw [e,natDegree_add_eq_left_of_natDegree_lt l,natDegree_X_pow]
  decide

instance cubicFact : Fact (Irreducible p.cubic) := ⟨p.irreducible_cubic⟩
abbrev FunctionField := AdjoinRoot p.cubic

example : Field p.FunctionField := inferInstance

end Orchard.PencilProfile
