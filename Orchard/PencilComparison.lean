import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Matching strictly increasing coordinates

Two traversals of a real interval agree for as long as both are
defined if they start together, advance strictly and have matching
velocities at equal positions. Only interior derivatives are used.
-/

noncomputable section
open Set Filter Topology

namespace Orchard

structure PositiveMotion (f f' : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : ContinuousOn f (Icc a b)
  deriv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t
  pos : ∀ t ∈ Ioo a b, 0 < f' t

namespace PositiveMotion

variable {f f' g g' : ℝ → ℝ} {a b : ℝ}

theorem strict (h : PositiveMotion f f' a b) : StrictMonoOn f (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) h.cont
  rw [interior_Icc]
  intro t ht
  rw [(h.deriv t ht).deriv]
  exact h.pos t ht

def inverse (f : ℝ → ℝ) (a b : ℝ) : ℝ → ℝ := Function.invFunOn f (Icc a b)

theorem left (h : PositiveMotion f f' a b) :
    LeftInvOn (inverse f a b) f (Icc a b) := h.strict.injOn.leftInvOn_invFunOn

theorem right (h : PositiveMotion f f' a b) (hab : a ≤ b) {y : ℝ} (hy : y ∈ Icc (f a) (f b)) :
    inverse f a b y ∈ Icc a b ∧ f (inverse f a b y) = y :=
  Function.invFunOn_pos (intermediate_value_Icc hab h.cont hy)

theorem inv_cont (h : PositiveMotion f f' a b) (hab : a ≤ b) :
    ContinuousOn (inverse f a b) (Icc (f a) (f b)) := by
  have he := (continuousOn_iff_continuous_domRestrict.mp h.cont).isClosedEmbedding
    h.strict.injOn.injective
  apply ContinuousOn.mono _ (intermediate_value_Icc hab h.cont)
  rw [← range_domRestrict,← image_univ,he.isInducing.continuousOn_image_iff]
  apply continuous_subtype_val.continuousOn.congr
  exact fun x _ => h.left x.property

theorem inv_inside (h : PositiveMotion f f' a b) (hab : a ≤ b) :
    MapsTo (inverse f a b) (Ioo (f a) (f b)) (Ioo a b) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := intermediate_value_Ioo hab h.cont hy
  rwa [h.left (Ioo_subset_Icc_self hx)]

theorem inv_deriv (h : PositiveMotion f f' a b) (hab : a ≤ b) {y : ℝ} (hy : y ∈ Ioo (f a) (f b)) :
    HasDerivAt (inverse f a b) (f' (inverse f a b y))⁻¹ y := by
  have hn := Icc_mem_nhds hy.1 hy.2
  exact HasDerivAt.of_local_left_inverse ((h.inv_cont hab).continuousAt hn)
    (h.deriv _ (h.inv_inside hab hy)) (h.pos _ (h.inv_inside hab hy)).ne'
    ((eventually_mem_set.mpr hn).mono fun _ hz => (h.right hab hz).2)

theorem end_le (h : PositiveMotion f f' a b) (k : PositiveMotion g g' a b)
    (hab : a < b) (he : f a = g a)
    (hd : ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, f u = g v → f' u = g' v) :
    f b ≤ g b := by
  by_contra! hgt
  let w := inverse f a b ∘ g
  have hmap : MapsTo g (Icc a b) (Icc (f a) (f b)) := by
    intro u hu
    have hu' := k.strict.monotoneOn.mapsTo_Icc hu
    exact ⟨he.le.trans hu'.1,hu'.2.trans hgt.le⟩
  have hc : ContinuousOn w (Icc a b) := (h.inv_cont hab.le).comp k.cont hmap
  have hfg (u) (hu : u ∈ Icc a b) : f (w u) = g u := (h.right hab.le (hmap hu)).2
  have hw (u) (hu : u ∈ Ioo a b) : HasDerivAt w 1 u := by
    have hu' := k.strict.mapsTo_Ioo hu
    have ht : g u ∈ Ioo (f a) (f b) := ⟨he.le.trans_lt hu'.1,hu'.2.trans hgt⟩
    have hh := hd _ (h.inv_inside hab.le ht) _ hu (hfg u (Ioo_subset_Icc_self hu))
    have hm := (h.inv_deriv hab.le ht).comp u (k.deriv _ hu)
    rw [hh,inv_mul_cancel₀ (k.pos _ hu).ne'] at hm
    exact hm
  obtain ⟨u,hu,hm⟩ := exists_hasDerivAt_eq_slope w (fun _ => 1) hab hc hw
  have ha : w a = a := by
    unfold w
    rw [Function.comp_apply,← he,h.left (left_mem_Icc.mpr hab.le)]
  rw [ha,eq_div_iff (sub_ne_zero.mpr hab.ne')] at hm
  have hb : w b = b := by linarith only [hm]
  have he' := hfg b (right_mem_Icc.mpr hab.le)
  rw [hb] at he'
  exact hgt.ne he'.symm

theorem end_eq (h : PositiveMotion f f' a b) (k : PositiveMotion g g' a b)
    (hab : a < b) (he : f a = g a)
    (hd : ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, f u = g v → f' u = g' v) :
    f b = g b :=
  le_antisymm (h.end_le k hab he hd) (k.end_le h hab he.symm
    fun v hv u hu e => (hd u hu v hv e.symm).symm)

end PositiveMotion
end Orchard

#print axioms Orchard.PositiveMotion.inv_deriv
#print axioms Orchard.PositiveMotion.end_eq
