import Orchard.PencilSpeed

/-!
# Coordinates of smooth points on a pencil line

Use the depressed variable as the root coordinate. Determinants
recover both the direction and the root from any homogeneous
representative in the chart, including points at infinity.
-/

noncomputable section
open scoped Classical
open Polynomial

namespace Orchard.ProjectiveCubic.PencilAxes

open Homogeneous (det)

variable {K : Curve} (p : PencilAxes K) {t s u v : ℝ} {r q : Pt K}

def raw (t s : ℝ) := (s-p.polynomial.quad.eval t)/(3*p.polynomial.lead)
def loc (t s : ℝ) := p.slot t (p.raw t s)
def den (X : Homogeneous) := det X p.V p.E
def param (X : Homogeneous) := det p.U X p.E / p.den X
def radial (X : Homogeneous) := det p.U p.V X / p.den X
def slotCoord (X : Homogeneous) := p.polynomial.center (p.param X) (p.radial X)

@[simp] theorem center_raw (t s : ℝ) : p.polynomial.center t (p.raw t s) = s := by
  rw [PencilPolynomial.center,raw,mul_div_cancel₀ _
    (mul_ne_zero (by norm_num) p.polynomial.nonzero),sub_add_cancel]

@[simp] theorem raw_center (t s : ℝ) : p.raw t (p.polynomial.center t s) = s := by
  rw [raw,PencilPolynomial.center,add_sub_cancel_right]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) p.polynomial.nonzero)

theorem den_slot (t s : ℝ) : p.den (p.slot t s) = det p.U p.V p.E := by
  simp [den,slot,axis,det_comb]

theorem param_slot (t s : ℝ) : p.param (p.slot t s) = t := by
  rw [param,den_slot,div_eq_iff p.base]
  dsimp only [slot,axis,comb,det]
  ring1

theorem radial_slot (t s : ℝ) : p.radial (p.slot t s) = s := by
  rw [radial,den_slot,div_eq_iff p.base]
  dsimp only [slot,axis,comb,det]
  ring1

theorem coordinates (h : Represents r (p.loc t s)) :
    p.den r.rep ≠ 0 ∧ p.param r.rep = t ∧ p.slotCoord r.rep = s := by
  obtain ⟨c,hc,he⟩ := h
  have hd := p.den_slot t (p.raw t s)
  have ht := p.param_slot t (p.raw t s)
  have hs := p.radial_slot t (p.raw t s)
  unfold loc at he
  rw [he,den,det_scale_left] at hd
  have hn : p.den r.rep ≠ 0 := right_ne_zero_of_mul (hd.symm ▸ p.base)
  rw [he,param,den,det_scale_left,det_flip,det_scale_left,det_flip r.rep,
      mul_neg,neg_neg] at ht
  rw [he,radial,den,det_scale_left,det_scale_right,mul_div_mul_left _ _ hc] at hs
  have ht' : p.param r.rep = t := by
    unfold param den
    rwa [mul_div_mul_left _ _ hc] at ht
  refine ⟨hn,ht',?_⟩
  rw [slotCoord,ht',radial,den,hs,center_raw]

theorem representation (r : Pt K) (hd : p.den r.rep ≠ 0) :
    Represents r (p.loc (p.param r.rep) (p.slotCoord r.rep)) := by
  rw [loc,slotCoord,raw_center]
  refine ⟨det p.U p.V p.E / p.den r.rep,div_ne_zero p.base hd,?_⟩
  apply Homogeneous.ext <;> dsimp only [slot,axis,param,radial,comb,Homogeneous.scale] <;>
    field_simp <;> dsimp only [den,det] <;> ring1

theorem loc_zero : value K.F (p.loc t s) = 0 ↔ p.profile.value t s = 0 := by
  have he := p.polynomial.depress t (p.raw t s)
  rw [center_raw,eval_slot] at he
  change _ ↔ s^3-3*p.polynomial.P.eval t*s+p.polynomial.Q.eval t = 0
  rw [he]
  have hn : 27*p.polynomial.lead^2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 p.polynomial.nonzero)
  exact (mul_eq_zero_iff_left hn).symm

theorem loc_smooth (hn : s^2-p.profile.P.eval t ≠ 0) : Smooth K.F (p.loc t s) := by
  have he := p.polar_slot t (p.raw t s)
  rw [center_raw] at he
  exact ⟨p.E,right_ne_zero_of_mul (he.symm ▸ hn)⟩

theorem loc_exists (he : p.profile.value t s = 0) (hn : s^2-p.profile.P.eval t ≠ 0) :
    ∃ q : Pt K, Represents q (p.loc t s) := by
  obtain ⟨q,c,hc,hq⟩ := point_exists K (p.slot_valid t (p.raw t s))
    ((p.loc_zero).mpr he) (p.loc_smooth hn)
  exact ⟨q,Represents.of_scale (hq ▸ represents_self q) hc⟩

end Orchard.ProjectiveCubic.PencilAxes

#print axioms Orchard.ProjectiveCubic.PencilAxes.coordinates
#print axioms Orchard.ProjectiveCubic.PencilAxes.representation
#print axioms Orchard.ProjectiveCubic.PencilAxes.loc_exists
