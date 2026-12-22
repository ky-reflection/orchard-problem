import Orchard.PencilMiddle
import Mathlib.Tactic.LinearCombination

/-!
# Ordered roots up to a marked tangency

The two extreme roots are obtained by solving the quadratic left
after removing the middle root. Their difference stays positive
at both possible kinds of marked tangency.
-/

noncomputable section
open Set Polynomial

namespace Orchard.PencilProfile

def separation (p : PencilProfile) (t : ℝ) :=
  Real.sqrt (12*p.P.eval t-3*p.middle t^2)

def lower (p : PencilProfile) (t : ℝ) := (-p.middle t-p.separation t)/2
def upper (p : PencilProfile) (t : ℝ) := (-p.middle t+p.separation t)/2

variable {p : PencilProfile} {t x : ℝ}

namespace Visible

theorem radicand_pos (h : p.Visible t) : 0 < 12*p.P.eval t - 3*p.middle t^2 := by
  linarith only [h.1,h.middle_sq]

theorem sep_sq (h : p.Visible t) : p.separation t ^ 2 = 12*p.P.eval t-3*p.middle t^2 :=
  Real.sq_sqrt h.radicand_pos.le

theorem sep_pos (h : p.Visible t) : 0 < p.separation t := Real.sqrt_pos.2 h.radicand_pos

theorem extremes (h : p.Visible t) : p.lower t < p.upper t := by
  rw [lower,upper]
  linarith only [h.sep_pos]

theorem factor (h : p.Visible t) (x : ℝ) :
    p.value t x = (x-p.lower t)*(x-p.middle t)*(x-p.upper t) := by
  have he := h.middle_root
  rw [value] at he
  rw [value,lower,upper]
  linear_combination he + (x-p.middle t)/4 * h.sep_sq

theorem lower_root (h : p.Visible t) : p.value t (p.lower t) = 0 := by simp [h.factor]
theorem upper_root (h : p.Visible t) : p.value t (p.upper t) = 0 := by simp [h.factor]

theorem root_iff (h : p.Visible t) : p.value t x = 0 ↔
    x = p.lower t ∨ x = p.middle t ∨ x = p.upper t := by
  rw [h.factor]
  simp only [mul_eq_zero,sub_eq_zero,or_assoc]

theorem strict (h : p.Visible t) (hd : 0 < p.discr.eval t) :
    p.Three t (p.lower t) (p.middle t) (p.upper t) := by
  have he : |3*p.middle t| < p.separation t := by
    by_contra! hle
    have h₂ := pow_le_pow_left₀ h.sep_pos.le hle 2
    rw [sq_abs,h.sep_sq] at h₂
    linarith only [h.middle_strict hd,h₂]
  constructor
  · rw [lower]
    linarith only [(abs_lt.mp he).1]
  · rw [upper]
    linarith only [(abs_lt.mp he).2]
  · exact h.lower_root
  · exact h.middle_root
  exact h.upper_root

theorem double (h : p.Visible t) (hd : p.discr.eval t = 0) :
    p.middle t = p.lower t ∨ p.middle t = p.upper t := by
  have hn : 0 < 4*p.P.eval t-p.middle t^2 := by linarith only [h.1,h.middle_sq]
  rw [h.middle_discr] at hd
  have h₁ : p.P.eval t = p.middle t^2 :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hd).resolve_right hn.ne'))
  apply or_iff_not_imp_left.mpr
  intro hne
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [mul_zero,lower,upper]
  linarith only [h.sep_sq,h₁]

end Visible

theorem two_visible {x y : ℝ} (hx : p.value t x = 0) (hy : p.value t y = 0) (hne : x ≠ y) :
    p.Visible t := by
  have hh := two_roots hne hx hy
  have hp : 0 < p.P.eval t := by
    have ht : 0 < (x-y)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    linarith only [hh,ht,sq_nonneg (x+y)]
  have hp' : p.P.eval t = (x^2+x*y+y^2)/3 := by linarith only [hh]
  rw [value,hp'] at hx
  have hq : p.Q.eval t = x*y*(x+y) := by linarith only [hx]
  refine ⟨hp,?_⟩
  rw [discr_eval,hp',hq]
  have he : 4*((x^2+x*y+y^2)/3)^3 - (x*y*(x+y))^2 =
      ((x-y)*(2*x+y)*(x+2*y))^2/27 := by ring
  rw [he]
  positivity

end Orchard.PencilProfile

#print axioms Orchard.PencilProfile.Visible.strict
#print axioms Orchard.PencilProfile.Visible.double
#print axioms Orchard.PencilProfile.Visible.factor
#print axioms Orchard.PencilProfile.two_visible
