import Orchard.ArcCongruence

/-!
# Three phases forming an equilateral triangle

Two phase equations and distinct endpoint labels force the sum of
the three unit vectors to vanish. The squared norm of a weighted
sum then depends only on the three integer multiplicities.
-/

namespace Orchard

open scoped RealInnerProductSpace

@[simp] theorem unitAngle_norm (u : ℝ) : ‖unitAngle u‖ = 1 := Complex.norm_exp_ofReal_mul_I u

theorem unitAngle_ne (u : ℝ) : unitAngle u ≠ 0 := Complex.exp_ne_zero _

theorem arc_equilateral {x y t : ℂ} (hn : x ≠ 0) (hne : x ≠ y)
    (h₁ : y*t = x*x) (h₂ : t*t = x*y) : x+y+t = 0 := by
  have h₃ : y*y = x*t := by
    apply mul_left_cancel₀ hn
    calc
      x*(y*y) = y*(x*y) := by ring
      _ = x*(x*t) := by rw [← h₂,← mul_assoc,h₁,mul_assoc]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [mul_zero,show (x-y)*(x+y+t)=x*x-y*t+x*t-y*y by ring,h₁,h₃]
  ring

theorem arc_equilateral_norm {x y t : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ht : ‖t‖ = 1) (he : x+y+t = 0) (A B C : ℝ) :
    ‖A • x + B • y + C • t‖^2 = A*A+B*B+C*C-A*B-A*C-B*C := by
  have hxy : ‖x+y‖ = 1 := by rw [eq_neg_of_add_eq_zero_left he,norm_neg,ht]
  have hi := norm_add_sq_real x y
  rw [hx,hy,hxy] at hi
  have hi' : ⟪x,y⟫ = -(1/2:ℝ) := by linarith only [hi]
  rw [show A • x + B • y + C • t = (A-C) • x + (B-C) • y by
    rw [eq_neg_of_add_eq_zero_right he,smul_neg,smul_add,sub_smul,sub_smul]
    abel]
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hi',
    norm_smul,norm_smul,hx,hy,mul_one,mul_one,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs]
  ring

theorem arc_triangle_bound {x y t : ℂ} {r : ℤ} {A B C : ℕ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ht : ‖t‖ = 1)
    (hne : x ≠ y) (h₁ : y*t = x*x) (h₂ : t*t = x*y)
    (hr : 0 < r) (hs : (r:ℝ) ≤ 3*‖A • x + B • y + C • t‖) :
    r*r ≤ 9*((A:ℤ)*A+B*B+C*C-A*B-A*C-B*C) := by
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have he := arc_equilateral hn hne h₁ h₂
  have hh := pow_le_pow_left₀ (show 0 ≤ (r:ℝ) by exact_mod_cast hr.le) hs 2
  have heq := arc_equilateral_norm hx hy ht he A B C
  rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul] at heq
  rw [mul_pow,heq] at hh
  apply (Int.cast_le (R := ℝ)).mp
  push_cast
  linarith only [hh]

end Orchard

#print axioms Orchard.arc_equilateral
#print axioms Orchard.arc_equilateral_norm
#print axioms Orchard.arc_triangle_bound
