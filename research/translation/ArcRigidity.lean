import research.translation.CompileSlope
import research.translation.SlopeElimination
import Orchard.PencilConnection
noncomputable section
open scoped Classical
open Filter Polynomial
namespace Orchard.ProjectiveCubic.PencilAxes
open Homogeneous (det)
variable {K : Curve} {p : PencilAxes K}

open RealRows.TheoremC.Spectrum.Elim
open Set Topology
variable {x : ℝ → Pt K} {a b : ℝ} {B : Finset (Pt K)} {A : Bi} {u v w : ℝ → ℝ}

def profileLaw (p : PencilAxes K) (x : ℝ → Pt K) (v w : ℝ → ℝ) (t : ℝ) :=
  let r := p.param (x t).rep
  p.profile.P.eval r ≠ 0 ∧ ∃ d : ℝ, 0 < d ∧ HasDerivAt v (d*w t) t ∧
    p.profile.Hits 1 d r

theorem increasing_bound (p : PencilAxes K) (arc : CubicArc x w a b)
    (inc : PositiveMotion u w a b) (hab : a < b)
    (law : ∀ t ∈ Ioo a b, p.profileLaw x v w t)
    (cont : ContinuousOn (fun t => p.param (x t).rep) (Ioo a b))
    (cl : GridClosed B) (s : Finset ℝ) (inside : ∀ t ∈ s, t ∈ Ioo a b)
    (site : ∀ t ∈ s, x t ∈ B)
    (fit : Fits 4 A) (ne : A ≠ 0)
    (eq : ∀ t ∈ Ioo a b, MvPolynomial.eval (xy (u t) (v t)) A = 0) :
    s.card ≤ 768 := by
  let g := PositiveMotion.inverse u a b
  let U := Ioo (u a) (u b)
  let z := fun t => p.slopeValue (x (g t))
  have tr (t : ℝ) (ht : t ∈ U) : tracks (v ∘ g) z t := by
    have m := inc.inv_inside hab.le ht
    obtain ⟨n,d,pos,der,r⟩ := law _ m
    change HasDerivAt v (d*w (g t)) (g t) at der
    refine ⟨d,pos,?_,?_⟩
    · have e := der.comp t (inc.inv_deriv hab.le ht)
      change HasDerivAt (v ∘ g) (d*w (g t)*(w (g t))⁻¹) t at e
      rwa [mul_assoc,mul_inv_cancel₀ (inc.pos _ m).ne',mul_one] at e
    exact (div_eq_iff (pow_ne_zero 3 n)).mpr r
  have ct (t : ℝ) (ht : t ∈ U) : ContinuousAt z t := by
    have m := inc.inv_inside hab.le ht
    have c := (cont.continuousAt (isOpen_Ioo.mem_nhds m)).comp
      (inc.inv_cont hab.le |>.continuousAt (Icc_mem_nhds ht.1 ht.2))
    exact ((p.profile.Q.differentiable.continuous.continuousAt.comp c).pow 2).div
      ((p.profile.P.differentiable.continuous.continuousAt.comp c).pow 3) (pow_ne_zero 3 (law _ m).1)
  obtain ⟨T,len,n,h⟩ := tests fit ne (v ∘ g) z
  have te (t : ℝ) (ht : t ∈ U) : ∃ c ∈ T, test c t (z t) = 0 := by
    have o : ∀ᶠ r in 𝓝 t, r ∈ U := isOpen_Ioo.mem_nhds ht
    apply h t (ct t ht) (o.mono tr)
    filter_upwards [o] with r hr
    have e := eq _ (inc.inv_inside hab.le hr)
    rw [(inc.right hab.le (Ioo_subset_Icc_self hr)).2] at e
    exact e
  obtain ⟨t,ht⟩ := Set.nonempty_Ioo.mpr hab
  obtain ⟨pn,d,pos,_,hit⟩ := law t ht
  have trans := p.slope_trans one_pos pos pn hit
  have non : p.profile.P ≠ 0 := fun h => pn (by rw [h,eval_zero])
  have sub : (s : Set ℝ) ⊆ Icc a b := fun r hr => Ioo_subset_Icc_self (inside r hr)
  rw [← Finset.card_image_of_injOn (inc.strict.injOn.mono sub)]
  have lt := inc.strict (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  apply le_trans (p.compiled_marks (arc.unit inc hab.le) lt cl (s.image u) _ _ non trans T n te)
  · unfold rank at len
    have := fit false
    have := fit true
    omega
  · intro r hr
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hr
    exact inc.strict.mapsTo_Ioo (inside _ hy)
  intro r hr
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hr
  rw [Function.comp_apply,inc.left (sub hy)]
  exact site y hy

theorem oriented_bound (p : PencilAxes K) (arc : CubicArc x w a b)
    (uc : ContinuousOn u (Icc a b)) (du : ∀ t ∈ Ioo a b, HasDerivAt u (w t) t)
    (wc : ContinuousOn w (Ioo a b)) (wn : ∀ t ∈ Ioo a b, w t ≠ 0)
    (hab : a < b) (law : ∀ t ∈ Ioo a b, p.profileLaw x v w t)
    (cont : ContinuousOn (fun t => p.param (x t).rep) (Ioo a b))
    (cl : GridClosed B) (s : Finset ℝ) (inside : ∀ t ∈ s, t ∈ Ioo a b)
    (site : ∀ t ∈ s, x t ∈ B)
    (fit : Fits 4 A) (ne : A ≠ 0)
    (eq : ∀ t ∈ Ioo a b, MvPolynomial.eval (xy (u t) (v t)) A = 0) :
    s.card ≤ 768 := by
  by_cases n : ∃ t ∈ Ioo a b, w t < 0
  case neg =>
    exact p.increasing_bound arc ⟨uc,du,fun t ht => (lt_of_le_of_ne
      (not_lt.mp (fun e => n ⟨t,ht,e⟩)) (wn t ht).symm)⟩ hab law cont cl s inside site fit ne eq
  obtain ⟨t,ht,hn⟩ := n
  have neg (r) (hr : r ∈ Ioo a b) : w r < 0 := by
    by_contra! e
    obtain ⟨y,hy,k⟩ := isPreconnected_Ioo.intermediate_value ht hr wc ⟨hn.le,e⟩
    exact wn y hy k
  have rev : MapsTo (fun r : ℝ => -r) (Ioo (-b) (-a)) (Ioo a b) :=
    fun r hr => ⟨by linarith [hr.2],by linarith [hr.1]⟩
  have inc : PositiveMotion (fun r => u (-r)) (fun r => -w (-r)) (-b) (-a) := by
    refine ⟨uc.comp continuous_neg.continuousOn (fun r hr =>
      ⟨by linarith [hr.2],by linarith [hr.1]⟩),?_,fun r hr => neg_pos.mpr (neg _ (rev hr))⟩
    intro r hr
    simpa only [mul_neg_one] using! (du _ (rev hr)).comp r (hasDerivAt_id' r).neg
  rw [← Finset.card_image_of_injective s (show Function.Injective (fun r : ℝ => -r) from neg_injective)]
  refine p.increasing_bound (v := fun r => v (-r)) arc.reverse inc (neg_lt_neg hab) ?_
    (cont.comp continuous_neg.continuousOn rev) cl _ ?_ ?_ fit ne (fun r hr => eq _ (rev hr))
  · intro r hr
    obtain ⟨nz,d,pos,der,k⟩ := law _ (rev hr)
    refine ⟨nz,d,pos,?_,k⟩
    simpa only [mul_neg_one,mul_neg,mul_one] using! der.comp r (hasDerivAt_id' r).neg
  · intro r hr
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨neg_lt_neg (inside _ hz).2,neg_lt_neg (inside _ hz).1⟩
  intro r hr
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hr
  rw [neg_neg]; exact site _ hz

end Orchard.ProjectiveCubic.PencilAxes
