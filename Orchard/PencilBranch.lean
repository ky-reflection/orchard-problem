import Orchard.PencilMark
import Orchard.PencilContinuity
import Orchard.PencilArc

/-!
# Lifting a simple root branch to a projective arc

All roots are simple on the open interval. At the two marks the
grid supplies smooth limiting sites, including the case where two
branches meet. The pencil parameter distinguishes points on the
same branch at different times.
-/

noncomputable section
open scoped Classical
open Set Filter Topology Polynomial

namespace Orchard.ProjectiveCubic.PencilAxes

variable {K : Curve} {p : PencilAxes K} {P : Finset (Pt K)} {a b t : ℝ}
  {s : ℝ → ℝ} {x : ℝ → Pt K}

structure Branch (p : PencilAxes K) (s : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : ContinuousOn s (Icc a b)
  zero : ∀ t ∈ Icc a b, p.profile.value t (s t) = 0
  simple : ∀ t ∈ Ioo a b, s t ^ 2-p.profile.P.eval t ≠ 0

def motion (p : PencilAxes K) (s : ℝ → ℝ) (t : ℝ) := p.speed t (s t)

theorem slot_deriv (p : PencilAxes K) {g : ℝ → ℝ} {v : ℝ} (h : HasDerivAt g v t) :
    CoordDeriv (fun u => p.slot u (g u)) t (comb p.V p.E 1 v) := by
  have hd (c e d : ℝ) :
      HasDerivAt (fun u => 1*(1*c+u*e)+g u*d) (1*e+v*d) t := by
    simp only [one_mul]
    have hh := ((hasDerivAt_id' t).mul_const e).const_add c
    simpa only [one_mul] using! hh.add (h.mul_const d)
  exact ⟨hd _ _ _,hd _ _ _,hd _ _ _⟩

namespace Branch

theorem raw_cont (h : p.Branch s a b) :
    ContinuousOn (fun u => p.raw u (s u)) (Icc a b) :=
  (h.cont.sub p.polynomial.quad.differentiable.continuous.continuousOn).div_const _

theorem loc_limit (h : p.Branch s a b) (ht : t ∈ Icc a b) :
    Approaches (fun u => p.loc u (s u)) (𝓝[Icc a b] t) (p.loc t (s t)) := by
  have h₁ : Approaches p.axis (𝓝[Icc a b] t) (p.axis t) :=
    (approaches_const p.U).combination (approaches_const p.V)
      tendsto_const_nhds (continuousWithinAt_id)
  exact h₁.combination (approaches_const p.E) tendsto_const_nhds (h.raw_cont t ht)

theorem differentiable (h : p.Branch s a b) (ht : t ∈ Ioo a b) :
    DifferentiableAt ℝ (fun u => p.raw u (s u)) t := by
  have hi := Icc_mem_nhds ht.1 ht.2
  have hd := PencilProfile.simple_deriv (h.cont.continuousAt hi)
    ((eventually_mem_set.mpr hi).mono h.zero) (h.simple t ht)
  exact (hd.sub p.polynomial.quad.differentiableAt).div_const _

theorem rate (h : p.Branch s a b)
    (hr : ∀ u ∈ Icc a b, Represents (x u) (p.loc u (s u))) (ht : t ∈ Ioo a b) :
    CurveRate x t (p.motion s t) := by
  have hi := Icc_mem_nhds ht.1 ht.2
  have hd := p.slot_deriv (h.differentiable ht).hasDerivAt
  have he := (eventually_mem_set.mpr hi).mono hr
  have hv := hd.tangent (F := K.F) (he.mono fun _ hz => hz.zero)
  have hn : (p.polynomial.center t (p.raw t (s t)))^2-p.profile.P.eval t ≠ 0 := by
    rw [center_raw]
    exact h.simple _ ht
  have hs := p.slot_rate he.self_of_nhds.zero hv hn
  rw [center_raw] at hs
  exact ⟨_,_,he,hd,hs⟩

theorem motion_cont (h : p.Branch s a b) : ContinuousOn (p.motion s) (Ioo a b) :=
  continuousOn_const.div (((h.cont.mono Ioo_subset_Icc_self).pow 2).sub
    p.profile.P.differentiable.continuous.continuousOn) h.simple

theorem lift (h : p.Branch s a b) (hc : GridClosed P)
    (ha : p.Marked P a) (hb : p.Marked P b) (hab : a < b) :
    ∃ x : ℝ → Pt K, x a ∈ P ∧ x b ∈ P ∧
      (∀ t ∈ Icc a b, Represents (x t) (p.loc t (s t))) ∧
      CubicArc x (p.motion s) a b := by
  obtain ⟨r,hr,ha'⟩ := ha.site hc (h.zero a (left_mem_Icc.mpr hab.le))
  obtain ⟨q,hq,hb'⟩ := hb.site hc (h.zero b (right_mem_Icc.mpr hab.le))
  have hv (t : ℝ) : ∃ z : Pt K, t ∈ Icc a b → Represents z (p.loc t (s t)) := by
    by_cases ht : t ∈ Icc a b
    · rcases ht.1.eq_or_lt with rfl|h₁
      · exact ⟨r,fun _ => ha'⟩
      rcases ht.2.eq_or_lt with rfl|h₂
      · exact ⟨q,fun _ => hb'⟩
      obtain ⟨z,hz⟩ := p.loc_exists (h.zero _ ht) (h.simple _ ⟨h₁,h₂⟩)
      exact ⟨z,fun _ => hz⟩
    exact ⟨r,fun hm => (ht hm).elim⟩
  choose x hx using hv
  refine ⟨x,?_,?_,hx,?_,fun t ht => h.rate hx ht,?_⟩
  · rwa [(hx _ (left_mem_Icc.mpr hab.le)).unique ha']
  · rwa [(hx _ (right_mem_Icc.mpr hab.le)).unique hb']
  · intro t ht
    exact PointLimit.of_rep (h.loc_limit ht) (hx t ht) (eventually_mem_nhdsWithin.mono hx)
  intro t ht u hu he
  have hd := (p.coordinates (hx t ht)).2.1
  rw [he] at hd
  exact hd.symm.trans (p.coordinates (hx u hu)).2.1

end Branch
end Orchard.ProjectiveCubic.PencilAxes

#print axioms Orchard.ProjectiveCubic.PencilAxes.Branch.rate
#print axioms Orchard.ProjectiveCubic.PencilAxes.Branch.motion_cont
#print axioms Orchard.ProjectiveCubic.PencilAxes.Branch.lift
