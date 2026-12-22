import Orchard.PencilRotate

/-!
# Choosing an unmarked direction at infinity

An initial change of chart avoids all grid sites at infinity in
the parameter line. If the resulting discriminant is not positive
everywhere, omit a nonpositive direction instead. A marked zero
has nearby negative directions, which are necessarily unmarked.
-/

noncomputable section
open scoped Classical
open Filter Topology

namespace Orchard.ProjectiveCubic.PencilAxes

open Homogeneous (det)

variable {K : Curve} (p : PencilAxes K) {P : Finset (Pt K)} {t : ℝ} {r q : Pt K}

def Clear (p : PencilAxes K) (P : Finset (Pt K)) : Prop :=
  ∀ r ∈ P, ∀ q ∈ P, r ≠ q → p.den r.rep = 0 → p.den q.rep ≠ 0

theorem independent (r : Pt K) : Independent r.rep p.E := by
  by_contra hn
  obtain ⟨a,ha⟩ := scaled_of_dependent r.normal.valid hn
  apply p.off
  rw [ha,value_scale,r.zero,mul_zero]

theorem param_of_omitted (hr : (p.rotate t).den r.rep = 0) :
    p.den r.rep ≠ 0 ∧ p.param r.rep = t := by
  have ht : det p.U r.rep p.E = t*p.den r.rep := by
    change det r.rep (comb p.U p.V 1 t) p.E = 0 at hr
    rw [det_flip,det_comb,det_flip p.V] at hr
    unfold den
    linarith only [hr]
  have hn : p.den r.rep ≠ 0 := by
    intro he
    have hu : det r.rep p.E p.U = 0 := by rw [← det_cycle,ht,he,mul_zero]
    have hv : det r.rep p.E p.V = 0 := by
      unfold den at he
      rw [← det_cycle,det_flip,he,neg_zero]
    obtain ⟨a,b,ha⟩ := (p.independent r).span hu
    obtain ⟨c,d,hc⟩ := (p.independent r).span hv
    apply p.base
    rw [ha,hc,det_comb_comb,det_repeat_right,mul_zero]
  exact ⟨hn,(div_eq_iff hn).mpr ht⟩

theorem marked_pair (hr : r ∈ P) (hq : q ∈ P) (hne : r ≠ q)
    (hr' : p.den r.rep ≠ 0) (hq' : p.den q.rep ≠ 0)
    (he : p.param r.rep = t) (hf : p.param q.rep = t) : p.Marked P t := by
  have h₁ := p.representation r hr'
  have h₂ := p.representation q hq'
  rw [he] at h₁
  rw [hf] at h₂
  refine ⟨_,_,⟨r,hr,h₁⟩,⟨q,hq,h₂⟩,?_⟩
  intro hh
  rw [hh] at h₁
  exact hne (h₁.unique h₂)

theorem rotate_clear (ht : ¬p.Marked P t) : (p.rotate t).Clear P := by
  intro r hr q hq hne he hf
  obtain ⟨hr',he'⟩ := p.param_of_omitted he
  obtain ⟨hq',hf'⟩ := p.param_of_omitted hf
  exact ht (p.marked_pair hr hq hne hr' hq' he' hf')

theorem nonpositive (hc : GridClosed P) (ht : p.profile.discr.eval t ≤ 0) :
    ∃ u, ¬p.Marked P u ∧ p.profile.discr.eval u ≤ 0 := by
  by_cases h : p.Marked P t
  · obtain ⟨u,hu⟩ := ((h.regular hc).negative (le_antisymm ht h.visible.2)).exists
    exact ⟨u,fun h' => hu.not_ge h'.visible.2,hu.le⟩
  exact ⟨t,h,ht⟩

theorem choose_chart (hc : GridClosed P) :
    ∃ q : PencilAxes K, q.E = p.E ∧ q.Clear P ∧ GoodCut q.profile.discr := by
  obtain ⟨u,hu⟩ := (P.image (fun r => p.param r.rep)).exists_notMem
  have hm : ¬p.Marked P u := by
    rintro ⟨s,_,⟨r,hr,he⟩,_⟩
    exact hu (Finset.mem_image.mpr ⟨r,hr,(p.coordinates he).2.1⟩)
  let q := p.rotate u
  by_cases hp : ∀ t, 0 < q.profile.discr.eval t
  · exact ⟨q,rfl,p.rotate_clear hm,.inr hp⟩
  push Not at hp
  obtain ⟨t,ht⟩ := hp
  obtain ⟨v,hv,hv'⟩ := q.nonpositive hc ht
  exact ⟨q.rotate v,rfl,q.rotate_clear hv,.inl (by rw [q.rotated_discr]; exact hv')⟩

end Orchard.ProjectiveCubic.PencilAxes

#print axioms Orchard.ProjectiveCubic.PencilAxes.rotate_clear
#print axioms Orchard.ProjectiveCubic.PencilAxes.choose_chart
