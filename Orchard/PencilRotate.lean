import Orchard.PencilChains

/-!
# Changing the missing direction of a pencil chart

The missing direction is the second basis vector. Replacing it
by the old direction of parameter t makes the coefficient of
degree six in the new discriminant equal to the old discriminant
evaluated at t. This includes a drop in degree at a zero.
-/

noncomputable section
open Polynomial

namespace Orchard.ProjectiveCubic.PencilAxes

open Homogeneous (det)

variable {K : Curve} (p : PencilAxes K)

def rotate (t : ℝ) : PencilAxes K where
  E := p.E
  U := p.V
  V := p.axis t
  off := p.off
  base := by
    rw [det_flip,axis,det_comb,det_repeat,mul_zero,add_zero,one_mul]
    exact neg_ne_zero.mpr p.base

theorem rotated_quad (t : ℝ) :
    (p.rotate t).polynomial.quad.coeff 1 = p.polynomial.quad.eval t := by
  simp [polynomial,rotate,axis,D_comb]
  ring

theorem rotated_linear (t : ℝ) :
    (p.rotate t).polynomial.linear.coeff 2 = p.polynomial.linear.eval t := by
  simp [polynomial,rotate,axis]
  rw [polar_expansion K.F p.U p.V p.E t]
  ring

theorem rotated_const (t : ℝ) :
    (p.rotate t).polynomial.const.coeff 3 = p.polynomial.const.eval t := by
  simp [polynomial,rotate,axis]
  rw [value_comb K.F p.U p.V 1 t]
  ring

theorem rotated_P (t : ℝ) :
    (p.rotate t).profile.P.coeff 2 = p.profile.P.eval t := by
  change (p.rotate t).polynomial.P.coeff 2 = p.polynomial.P.eval t
  rw [PencilPolynomial.P,coeff_sub,
    coeff_pow_of_natDegree_le (m := 2) (p.rotate t).polynomial.degree₂,
    coeff_C_mul,p.rotated_quad,p.rotated_linear]
  simp only [PencilPolynomial.P,eval_sub,eval_pow,eval_mul,eval_C]
  rfl

theorem rotated_Q (t : ℝ) :
    (p.rotate t).profile.Q.coeff 3 = p.profile.Q.eval t := by
  change (p.rotate t).polynomial.Q.coeff 3 = p.polynomial.Q.eval t
  rw [PencilPolynomial.Q,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    coeff_pow_of_natDegree_le (m := 3) (p.rotate t).polynomial.degree₂,
    coeff_mul_add_eq_of_natDegree_le (p.rotate t).polynomial.degree₂
      (p.rotate t).polynomial.degree₁,
    p.rotated_quad,p.rotated_linear,p.rotated_const]
  simp only [PencilPolynomial.Q,eval_add,eval_sub,eval_pow,eval_mul,eval_C]
  rfl

theorem rotated_discr (t : ℝ) :
    (p.rotate t).profile.discr.coeff 6 = p.profile.discr.eval t := by
  rw [PencilProfile.discr,coeff_sub,coeff_C_mul,
    coeff_pow_of_natDegree_le (m := 3) (p.rotate t).profile.degreeP,
    coeff_pow_of_natDegree_le (m := 2) (p.rotate t).profile.degreeQ,
    p.rotated_P,p.rotated_Q,p.profile.discr_eval]

end Orchard.ProjectiveCubic.PencilAxes

#print axioms Orchard.ProjectiveCubic.PencilAxes.rotated_discr
