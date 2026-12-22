import Orchard.PencilBranch
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Simplicity of a discriminant zero at a marked direction

At a double root the polar vanishes in the centre direction. It
cannot also vanish in the other chart direction because the site
is smooth. Differentiating with the depressed root held fixed gives
a nonzero derivative of the discriminant. In particular a marked
zero has values of each sign arbitrarily close by.
-/

noncomputable section
open Filter Topology Polynomial

namespace Orchard

def RegularMark (q : Polynomial ℝ) (t : ℝ) : Prop :=
  0 ≤ q.eval t ∧ (q.eval t = 0 → deriv q.eval t ≠ 0)

namespace RegularMark

variable {q : Polynomial ℝ} {t : ℝ}

theorem positive (h : RegularMark q t) : ∃ᶠ u in 𝓝 t, 0 < q.eval u := by
  by_contra hf
  have hn := not_frequently.mp hf
  have he := le_antisymm (le_of_not_gt hn.self_of_nhds) h.1
  have hl : IsLocalMax q.eval t := by
    filter_upwards [hn] with u hu
    exact (le_of_not_gt hu).trans he.ge
  exact h.2 he hl.deriv_eq_zero

theorem negative (h : RegularMark q t) (hz : q.eval t = 0) :
    ∃ᶠ u in 𝓝 t, q.eval u < 0 := by
  by_contra hf
  have hl : IsLocalMin q.eval t := by
    filter_upwards [not_frequently.mp hf] with u hu
    exact hz.le.trans (le_of_not_gt hu)
  exact h.2 hz hl.deriv_eq_zero

end RegularMark

namespace ProjectiveCubic.PencilAxes

open Homogeneous (det)

variable {K : Curve} {p : PencilAxes K} {P : Finset (Pt K)} {t x : ℝ}

theorem trans_dir (h : p.Site P t x) (hx : x^2 = p.profile.P.eval t) :
    D K.F (p.loc t x) p.V ≠ 0 := by
  have hz := p.loc_zero.mpr h.zero
  have he : D K.F (p.loc t x) p.E = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:ℝ) ≠ 0) p.polynomial.nonzero)
    rw [loc,polar_slot,center_raw,hx,sub_self,mul_zero]
  have hs : Smooth K.F (p.loc t x) := by
    obtain ⟨r,_,a,ha,hr⟩ := h
    rw [hr]
    exact r.smooth.scale ha
  obtain ⟨W,hw⟩ := hs
  intro hv
  have hd : det (p.loc t x) p.V p.E ≠ 0 := by
    change p.den (p.slot t (p.raw t x)) ≠ 0
    rw [den_slot]
    exact p.base
  apply mul_ne_zero hd hw
  have hh := dot_det (gradient K.F (p.loc t x)) (p.loc t x) p.V p.E W
  unfold D at he hv ⊢
  have hy := D_self K.F (p.loc t x)
  rw [hz,mul_zero] at hy
  unfold D at hy
  rw [hh,he,hv,hy]
  ring

theorem nonzero_variation (h : p.Site P t x) (hx : x^2 = p.profile.P.eval t) :
    p.profile.Q.derivative.eval t - 3*x*p.profile.P.derivative.eval t ≠ 0 := by
  let g (u : ℝ) := p.raw u x
  have hg : DifferentiableAt ℝ g t :=
    ((differentiableAt_const x).sub p.polynomial.quad.differentiableAt).div_const _
  have hd := ((p.slot_deriv hg.hasDerivAt).cubic K.F).const_mul (27*p.polynomial.lead^2)
  have hf : HasDerivAt (fun u => p.profile.value u x)
      (27*p.polynomial.lead^2 * D K.F (p.loc t x) (comb p.V p.E 1 (deriv g t))) t := by
    apply hd.congr_of_eventuallyEq
    filter_upwards with u
    have he := p.polynomial.depress u (p.raw u x)
    rw [center_raw,eval_slot] at he
    exact he
  have hu := ((hasDerivAt_const t (x^3)).sub
    (((p.profile.P.hasDerivAt t).const_mul 3).mul_const x)).add (p.profile.Q.hasDerivAt t)
  have hh := hf.unique hu
  have he : D K.F (p.loc t x) p.E = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:ℝ) ≠ 0) p.polynomial.nonzero)
    rw [loc,polar_slot,center_raw,hx,sub_self,mul_zero]
  rw [D_comb,he,mul_zero,add_zero,one_mul] at hh
  intro hz
  apply mul_ne_zero (mul_ne_zero (by norm_num : (27:ℝ) ≠ 0)
    (pow_ne_zero 2 p.polynomial.nonzero)) (trans_dir h hx)
  linarith only [hh,hz]

theorem Marked.regular (h : p.Marked P t) (hc : GridClosed P) :
    RegularMark p.profile.discr t := by
  have hv := h.visible
  refine ⟨hv.2,?_⟩
  intro hz
  have hn : 0 < 4*p.profile.P.eval t-p.profile.middle t^2 :=
    by linarith only [hv.1,hv.middle_sq]
  rw [hv.middle_discr] at hz
  have hx : p.profile.middle t^2 = p.profile.P.eval t :=
    (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_right hn.ne'))).symm
  have hx' : p.profile.middle t ≠ 0 := by
    intro he
    rw [he] at hx
    linarith only [hv.1,hx]
  have hq := hv.middle_root
  rw [PencilProfile.value,← hx] at hq
  have hq' : p.profile.Q.eval t = 2*p.profile.middle t^3 := by linarith only [hq]
  have he := nonzero_variation (h.site hc hv.middle_root) hx
  have hd := (((p.profile.P.hasDerivAt t).pow 3).const_mul 4).sub
    ((p.profile.Q.hasDerivAt t).pow 2)
  have hh : deriv p.profile.discr.eval t =
      -(4*p.profile.middle t^3)*(p.profile.Q.derivative.eval t -
        3*p.profile.middle t*p.profile.P.derivative.eval t) := by
    have hf : p.profile.discr.eval = fun u =>
        4*p.profile.P.eval u^3-p.profile.Q.eval u^2 := funext p.profile.discr_eval
    rw [hf]
    refine hd.deriv.trans ?_
    rw [← hx,hq']
    norm_num
    ring
  rw [hh]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hx'))) he

end ProjectiveCubic.PencilAxes
end Orchard

#print axioms Orchard.RegularMark.positive
#print axioms Orchard.RegularMark.negative
#print axioms Orchard.ProjectiveCubic.PencilAxes.Marked.regular
