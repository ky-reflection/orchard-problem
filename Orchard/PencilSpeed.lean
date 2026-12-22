import Orchard.PencilMeans
import Orchard.PencilAxes
import Orchard.PencilVelocity

/-!
# Speeds of the three real roots in one pencil chart

Testing at the centre of projection gives the same constant in the
numerator of all three speeds. Each denominator is the product of
the two differences to the other roots, up to a common factor.
-/

noncomputable section
open Polynomial

namespace Orchard

namespace PencilProfile.Three

variable {p : PencilProfile} {t x y z : ℝ} (h : p.Three t x y z)
include h

theorem products :
    3*(x^2-p.P.eval t)=(x-y)*(x-z) ∧
    3*(y^2-p.P.eval t)=(y-x)*(y-z) ∧
    3*(z^2-p.P.eval t)=(z-x)*(z-y) := by
  have h₁ := two_roots h.xy.ne h.left h.middle
  have he : z=-(x+y) := by linarith only [h.sum]
  rw [he]
  constructor
  · linarith only [h₁]
  constructor
  · linarith only [h₁]
  linarith only [h₁]

theorem simple : x^2-p.P.eval t ≠ 0 ∧ y^2-p.P.eval t ≠ 0 ∧ z^2-p.P.eval t ≠ 0 := by
  have hx := sub_ne_zero.mpr h.xy.ne
  have hy := sub_ne_zero.mpr h.yz.ne
  have hz := sub_ne_zero.mpr (h.xy.trans h.yz).ne
  refine ⟨right_ne_zero_of_mul (h.products.1.symm ▸ mul_ne_zero hx hz),
    right_ne_zero_of_mul (h.products.2.1.symm ▸ mul_ne_zero (sub_ne_zero.mpr h.xy.ne') hy),
    right_ne_zero_of_mul (h.products.2.2.symm ▸ mul_ne_zero
      (sub_ne_zero.mpr (h.xy.trans h.yz).ne') (sub_ne_zero.mpr h.yz.ne'))⟩

theorem rate_relation (c : ℝ) :
    (y-x)*(c/(x^2-p.P.eval t)) = (z-y)*(c/(z^2-p.P.eval t)) := by
  have hx := sub_ne_zero.mpr h.xy.ne
  have hy := sub_ne_zero.mpr h.yz.ne
  have hz := sub_ne_zero.mpr (h.xy.trans h.yz).ne
  have hr (u : ℝ) : c/u = 3*c/(3*u) := (mul_div_mul_left _ _ (by norm_num : (3:ℝ) ≠ 0)).symm
  rw [hr,hr (z^2-_),h.products.1,h.products.2.2,
    ← neg_sub x y,← neg_sub x z,← neg_sub y z]
  field_simp

theorem rate_sum (c : ℝ) :
    c/(x^2-p.P.eval t)+c/(y^2-p.P.eval t)+c/(z^2-p.P.eval t)=0 := by
  have hx := sub_ne_zero.mpr h.xy.ne
  have hy := sub_ne_zero.mpr h.yz.ne
  have hz := sub_ne_zero.mpr (h.xy.trans h.yz).ne
  have hr (u : ℝ) : c/u = 3*c/(3*u) := (mul_div_mul_left _ _ (by norm_num : (3:ℝ) ≠ 0)).symm
  rw [hr,hr (y^2-_),hr (z^2-_),h.products.1,h.products.2.1,h.products.2.2,
    ← neg_sub x y,← neg_sub x z,← neg_sub y z]
  field_simp
  ring

end PencilProfile.Three

namespace ProjectiveCubic.PencilAxes

open Homogeneous (det)

variable {K : Curve} (p : PencilAxes K)

def speed (t x : ℝ) : ℝ :=
  3*p.polynomial.lead*det p.U p.V p.E/(x^2-p.profile.P.eval t)

theorem polar_slot (t x : ℝ) :
    3*p.polynomial.lead*D K.F (p.slot t x) p.E =
      (p.polynomial.center t x)^2 - p.profile.P.eval t := by
  rw [slot,D_comb_right,axis,D_comb,polar_expansion]
  simp only [profile,PencilPolynomial.profile,PencilPolynomial.P,PencilPolynomial.center,
    polynomial,eval_mul,eval_add,eval_sub,eval_pow,eval_X,eval_C]
  ring

theorem speed_ne {t x : ℝ} (hn : x^2-p.profile.P.eval t ≠ 0) : p.speed t x ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) p.polynomial.nonzero) p.base) hn

theorem slot_rate {t x v : ℝ} (hx : value K.F (p.slot t x)=0)
    (hv : D K.F (p.slot t x) (comb p.V p.E 1 v)=0)
    (hn : (p.polynomial.center t x)^2 - p.profile.P.eval t ≠ 0) :
    TangentRate K.F (p.slot t x) (comb p.V p.E 1 v) (p.speed t (p.polynomial.center t x)) := by
  rw [← p.polar_slot] at hn
  have ht := right_ne_zero_of_mul hn
  apply tangentRate_of_transverse hx hv ht
  have he : det (p.slot t x) (comb p.V p.E 1 v) p.E = det p.U p.V p.E := by
    dsimp only [slot,axis,comb,det]
    ring
  rw [he,speed,← p.polar_slot]
  have ha := p.polynomial.nonzero
  field_simp

theorem branch_relations {t x y z : ℝ} (h : p.profile.Three t x y z) :
    p.speed t z ≠ 0 ∧ (y-x)*p.speed t x=(z-y)*p.speed t z ∧
      p.speed t x+p.speed t y+p.speed t z=0 :=
  ⟨p.speed_ne h.simple.2.2,h.rate_relation _,h.rate_sum _⟩

end ProjectiveCubic.PencilAxes
end Orchard

#print axioms Orchard.PencilProfile.Three.products
#print axioms Orchard.PencilProfile.Three.simple
#print axioms Orchard.ProjectiveCubic.PencilAxes.polar_slot
#print axioms Orchard.ProjectiveCubic.PencilAxes.slot_rate
#print axioms Orchard.ProjectiveCubic.PencilAxes.branch_relations
