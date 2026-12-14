import Orchard.PencilLocation
import Orchard.PencilRoots
import Orchard.PencilSites

/-!
# All three slots at a grid mark belong to the grid

Two distinct sites imply visibility of the direction. A further
distinct root is simple and gives a smooth point collinear with
the two sites, hence is their completion. At a tangency no further
distinct point is needed.
-/

noncomputable section
open scoped Classical
open Polynomial

namespace Orchard.ProjectiveCubic.PencilAxes

open Homogeneous (det)

variable {K : Curve} {p : PencilAxes K} {P : Finset (Pt K)} {t s u v w : ℝ} {r q : Pt K}

def Site (p : PencilAxes K) (P : Finset (Pt K)) (t s : ℝ) : Prop :=
  ∃ q ∈ P, Represents q (p.loc t s)

def Marked (p : PencilAxes K) (P : Finset (Pt K)) (t : ℝ) : Prop :=
  ∃ u v, p.Site P t u ∧ p.Site P t v ∧ u ≠ v

theorem Site.zero (h : p.Site P t s) : p.profile.value t s = 0 := by
  obtain ⟨_,_,he⟩ := h
  exact p.loc_zero.mp he.zero

theorem Marked.visible (h : p.Marked P t) : p.profile.Visible t := by
  obtain ⟨_,_,hu,hv,hn⟩ := h
  exact PencilProfile.two_visible hu.zero hv.zero hn

theorem loc_collinear (p : PencilAxes K) (t u v w : ℝ) :
    det (p.loc t u) (p.loc t v) (p.loc t w) = 0 := by
  rw [loc,loc,loc,slot,slot,slot,det_comb_comb,det_cycle,det_cycle,det_comb]
  simp

theorem loc_distinct (hr : Represents r (p.loc t u)) (hq : Represents q (p.loc t v))
    (hn : u ≠ v) : r ≠ q := by
  rintro rfl
  exact hn ((p.coordinates hr).2.2.symm.trans (p.coordinates hq).2.2)

theorem loc_triple {z : Pt K} (hr : Represents r (p.loc t u)) (hq : Represents q (p.loc t v))
    (hz : Represents z (p.loc t w)) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    star r q = z := by
  apply star_eq_iff.mpr
  apply Triple.of_distinct (loc_distinct hr hq huv) (loc_distinct hr hz huw)
    (loc_distinct hq hz hvw)
  obtain ⟨a,ha,he⟩ := hr
  obtain ⟨b,hb,hf⟩ := hq
  obtain ⟨c,hc,hg⟩ := hz
  have hd := p.loc_collinear t u v w
  rw [he,hf,hg,det_scale_left,det_scale_right,det_flip,det_scale_left,det_flip q.rep,
    mul_neg b,neg_neg] at hd
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left ha)).resolve_left hc)
    ).resolve_left hb

theorem Marked.site (h : p.Marked P t) (hc : GridClosed P)
    (hz : p.profile.value t w = 0) : p.Site P t w := by
  obtain ⟨u,v,hu,hv,hn⟩ := h
  by_cases hu' : u = w
  · rwa [← hu']
  by_cases hv' : v = w
  · rwa [← hv']
  have h₁ := PencilProfile.two_roots hn hu.zero hv.zero
  have h₂ := PencilProfile.two_roots hu' hu.zero hz
  have h₃ := PencilProfile.two_roots hv' hv.zero hz
  have hs : w^2-p.profile.P.eval t ≠ 0 := by
    intro he
    apply mul_ne_zero (sub_ne_zero.mpr hu') (sub_ne_zero.mpr hv')
    linarith only [h₁,h₂,h₃,he]
  obtain ⟨r,hr,h₄⟩ := hu
  obtain ⟨q,hq,h₅⟩ := hv
  obtain ⟨z,h₆⟩ := p.loc_exists hz hs
  exact ⟨z,(loc_triple h₄ h₅ h₆ hn hu' hv') ▸ hc r hr q hq,h₆⟩

end Orchard.ProjectiveCubic.PencilAxes

#print axioms Orchard.ProjectiveCubic.PencilAxes.Marked.visible
#print axioms Orchard.ProjectiveCubic.PencilAxes.loc_triple
#print axioms Orchard.ProjectiveCubic.PencilAxes.Marked.site
