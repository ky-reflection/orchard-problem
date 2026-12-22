import Orchard.PencilUnit
import Orchard.PencilTranslation

/-!
# Moving and reparametrizing unit speed paths

Fixed translations preserve both projective limits and velocities.
The chain rule can be used for changes of parameter at interior
times without assuming differentiability at either endpoint.
-/

noncomputable section
open Set Filter Topology

namespace Orchard.ProjectiveCubic

variable {K : Curve} {ι : Type*} {l : Filter ι} {z : ι → Pt K} {p : Pt K}
  {x : ℝ → Pt K} {a b c d t s : ℝ} {g : ℝ → ℝ}

theorem PointLimit.reflect (h : PointLimit z l p) {r : Pt K} (hr : r ≠ p) :
    PointLimit (fun i => star r (z i)) l (star r p) := by
  have hc : PointLimit (fun _ : ι => r) l r :=
    ⟨_,approaches_const r.rep,Eventually.of_forall fun _ => represents_self _⟩
  exact h.star_left r (hc.separate h hr)

theorem PointLimit.translate (h : PointLimit z l p) (o w : Pt K) :
    letI := asGroup o (medial K)
    PointLimit (fun i => z i+w) l (p+w) := by
  let _ := asGroup o (medial K)
  let _ := infinite_points K
  have hi : Function.Injective (fun r : Pt K => r-w) := fun _ _ he => sub_left_inj.mp he
  obtain ⟨r,⟨hr,_⟩,_,hq,_⟩ :=
    ((good_reflector p).and (hi.tendsto_cofinite.eventually (good_reflector (p+w)))).exists
  let q := r-w
  have he (u : Pt K) : star r u = star q (u+w) := by
    rw [← completion o (medial K) r u,← completion o (medial K) q (u+w)]
    unfold q
    abel
  have hn : q ≠ star r p := by rw [he]; exact hq.symm
  have hh := (h.reflect hr).reflect hn
  simp only [he,star_star] at hh
  exact hh

theorem CurveRate.comp (h : CurveRate x (g t) s) (hg : HasDerivAt g d t) :
    CurveRate (x ∘ g) t (s*d) := by
  obtain ⟨X,V,hx,hv,hr⟩ := h
  have hd : CoordDeriv (X ∘ g) t (V.scale d) := by
    constructor
    · rw [show (V.scale d).x = V.x*d from mul_comm _ _]
      exact hv.x.comp t hg
    · rw [show (V.scale d).y = V.y*d from mul_comm _ _]
      exact hv.y.comp t hg
    rw [show (V.scale d).z = V.z*d from mul_comm _ _]
    exact hv.z.comp t hg
  refine ⟨X ∘ g,V.scale d,hg.continuousAt.tendsto.eventually hx,hd,?_⟩
  intro R
  rw [Function.comp_apply,det_flip,det_scale_left,det_flip V,hr]
  ring

theorem UnitPath.translate (h : UnitPath x a b) (o w : Pt K) :
    letI := asGroup o (medial K)
    UnitPath (fun t => x t+w) a b :=
  ⟨fun t ht => (h.cont t ht).translate o w,fun t ht => (h.rate t ht).translate o w⟩

theorem UnitPath.shift (h : UnitPath x a b) :
    UnitPath (fun t => x (a+t)) 0 (b-a) := by
  let f (t : ℝ) := a+t
  have hf : Continuous f := continuous_const.add continuous_id
  have hm : MapsTo f (Icc 0 (b-a)) (Icc a b) := by
    intro t ht
    exact ⟨le_add_of_nonneg_right ht.1,by unfold f; linarith [ht.2]⟩
  constructor
  · intro t ht
    exact (h.cont _ (hm ht)).along (hf.continuousWithinAt.tendsto_nhdsWithin hm)
  intro t ht
  have hi : f t ∈ Ioo a b :=
    ⟨lt_add_of_pos_right _ ht.1,by unfold f; linarith [ht.2]⟩
  have hd : HasDerivAt f 1 t := (hasDerivAt_id' t).const_add a
  change CurveRate (x ∘ f) t 1
  simpa only [one_mul] using (h.rate _ hi).comp hd

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.PointLimit.translate
#print axioms Orchard.ProjectiveCubic.CurveRate.comp
#print axioms Orchard.ProjectiveCubic.UnitPath.translate
#print axioms Orchard.ProjectiveCubic.UnitPath.shift
