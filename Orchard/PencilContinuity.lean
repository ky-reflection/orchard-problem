import Orchard.PencilRoots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Continuity and interior derivatives of the three roots

The monotone inverse for the middle root only needs continuity up
to its endpoints. Differentiability on every simple branch follows
directly by dividing the difference of two cubic equations.
-/

noncomputable section
open Set Filter Topology Polynomial

namespace Orchard.PencilProfile

variable {p : PencilProfile} {t : ℝ} {S : Set ℝ}

theorem middle_cont (hs : ∀ t ∈ S, p.Visible t) : ContinuousOn p.middle S := by
  have hp := p.P.differentiable.continuous
  have hq := p.Q.differentiable.continuous
  have hc : Continuous p.scale := Real.continuous_sqrt.comp hp
  have ha : ContinuousOn p.argument S :=
    hq.continuousOn.div (hc.continuousOn.pow 3) (fun u hu => pow_ne_zero 3 (hs _ hu).scale_pos.ne')
  exact hc.continuousOn.mul ((middleMotion.inv_cont (by norm_num)).comp ha
    (fun u hu => (hs _ hu).domain))

theorem sep_cont (hs : ∀ t ∈ S, p.Visible t) : ContinuousOn p.separation S :=
  Real.continuous_sqrt.comp_continuousOn
    ((continuousOn_const.mul p.P.differentiable.continuous.continuousOn).sub
      (continuousOn_const.mul ((middle_cont hs).pow 2)))

theorem lower_cont (hs : ∀ t ∈ S, p.Visible t) : ContinuousOn p.lower S :=
  ((middle_cont hs).neg.sub (sep_cont hs)).div_const 2

theorem upper_cont (hs : ∀ t ∈ S, p.Visible t) : ContinuousOn p.upper S :=
  ((middle_cont hs).neg.add (sep_cont hs)).div_const 2

theorem simple_deriv {s : ℝ → ℝ} (hc : ContinuousAt s t)
    (he : ∀ᶠ u in 𝓝 t, p.value u (s u)=0)
    (hn : s t ^ 2-p.P.eval t ≠ 0) : DifferentiableAt ℝ s t := by
  let D (u : ℝ) := (s u)^2+s u*s t+(s t)^2-3*p.P.eval u
  let H (u : ℝ) := 3*s t*p.P.eval u-p.Q.eval u
  have hd : ContinuousAt D t :=
    (((hc.pow 2).add (hc.mul continuousAt_const)).add continuousAt_const).sub
      (continuousAt_const.mul p.P.differentiableAt.continuousAt)
  have h₀ : D t ≠ 0 := by unfold D; intro h; apply hn; linarith only [h]
  have hh : DifferentiableAt ℝ H t :=
    (differentiableAt_const (3*s t) |>.mul p.P.differentiableAt).sub p.Q.differentiableAt
  have hv : HasDerivAt s (deriv H t / D t) t := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply (hh.hasDerivAt.tendsto_slope.div
      (hd.tendsto.mono_left nhdsWithin_le_nhds) h₀).congr'
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [he,hd.tendsto.eventually_ne h₀] with u hu hd'
    have hv := he.self_of_nhds
    rw [value] at hu hv
    have hid : H u-H t = (s u-s t)*D u := by
      unfold H D
      linarith only [hu,hv]
    rw [Pi.div_apply,slope_def_field,slope_def_field,hid,mul_div_right_comm,mul_div_cancel_right₀ _ hd']
  exact hv.differentiableAt

end Orchard.PencilProfile

#print axioms Orchard.PencilProfile.middle_cont
#print axioms Orchard.PencilProfile.lower_cont
#print axioms Orchard.PencilProfile.upper_cont
#print axioms Orchard.PencilProfile.simple_deriv
