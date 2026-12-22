import Orchard.PencilSiteCount

/-!
# Site counts on arcs with variable intrinsic speed

An increasing primitive furnishes a unit speed parametrization
by inversion. Reversing the parameter covers the other sign.
Only interior sites enter the formula, so reversal preserves the count.
-/

noncomputable section
open scoped Classical
open Set Filter Topology

namespace Orchard.ProjectiveCubic

variable {K : Curve} {P : Finset (Pt K)} {a b δ : ℝ}
  {x : ℝ → Pt K} {f v : ℝ → ℝ}

structure CubicArc (x : ℝ → Pt K) (v : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : ∀ t ∈ Icc a b, PointLimit x (𝓝[Icc a b] t) (x t)
  rate : ∀ t ∈ Ioo a b, CurveRate x t (v t)
  simple : InjOn x (Icc a b)

namespace CubicArc

theorem unit (h : CubicArc x v a b) (hf : PositiveMotion f v a b) (hab : a ≤ b) :
    UnitPath (x ∘ PositiveMotion.inverse f a b) (f a) (f b) := by
  have hm : MapsTo (PositiveMotion.inverse f a b) (Icc (f a) (f b)) (Icc a b) :=
    fun _ ht => (hf.right hab ht).1
  constructor
  · intro t ht
    exact (h.cont _ (hm ht)).along ((hf.inv_cont hab _ ht).tendsto_nhdsWithin hm)
  intro t ht
  have hi := hf.inv_inside hab ht
  have hd := (h.rate _ hi).comp (hf.inv_deriv hab ht)
  rw [mul_inv_cancel₀ (hf.pos _ hi).ne'] at hd
  exact hd

theorem length_pos (h : CubicArc x v a b) (hf : PositiveMotion f v a b) (hab : a < b)
    (hs : GridScale P δ) (ha : x a ∈ P) (hb : x b ∈ P) :
    f b-f a = ((innerSites P x a b).card+1:ℝ)*δ := by
  let y := x ∘ PositiveMotion.inverse f a b
  have he {t} (ht : t ∈ Icc a b) : y (f t)=x t := by
    unfold y
    rw [Function.comp_apply,hf.left ht]
  have hi : InjOn y (Icc (f a) (f b)) := by
    intro s hs t ht hst
    obtain ⟨hs₁,hs₂⟩ := hf.right hab.le hs
    obtain ⟨ht₁,ht₂⟩ := hf.right hab.le ht
    exact hs₂.symm.trans ((congrArg f (h.simple hs₁ ht₁ hst)).trans ht₂)
  have hsit : innerSites P x a b = innerSites P y (f a) (f b) := by
    ext q
    rw [mem_innerSites,mem_innerSites]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨f t,hf.strict.mapsTo_Ioo ht,he (Ioo_subset_Icc_self ht)⟩
    rintro ⟨t,ht,rfl⟩
    exact ⟨_,hf.inv_inside hab.le ht,rfl⟩
  rw [hsit]
  have h₁ := left_mem_Icc.mpr hab.le
  have h₂ := right_mem_Icc.mpr hab.le
  apply hs.count (h.unit hf hab.le) hi (hf.strict h₁ h₂ hab)
  · change y (f a) ∈ P
    rwa [he h₁]
  change y (f b) ∈ P
  rwa [he h₂]

theorem reverse (h : CubicArc x v a b) :
    CubicArc (fun t => x (-t)) (fun t => -v (-t)) (-b) (-a) := by
  have hm : MapsTo (fun t : ℝ => -t) (Icc (-b) (-a)) (Icc a b) := by
    intro t ht
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  constructor
  · intro t ht
    exact (h.cont _ (hm ht)).along (continuous_neg.continuousWithinAt.tendsto_nhdsWithin hm)
  · intro t ht
    have hi : -t ∈ Ioo a b := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hd : HasDerivAt (fun t : ℝ => -t) (-1) t := (hasDerivAt_id' t).neg
    have hh := (h.rate _ hi).comp hd
    rw [mul_neg_one] at hh
    exact hh
  intro t ht s hs he
  exact neg_injective (h.simple (hm ht) (hm hs) he)

theorem length_neg (h : CubicArc x v a b) (hc : ContinuousOn f (Icc a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (v t) t) (hn : ∀ t ∈ Ioo a b, v t < 0)
    (hab : a < b) (hs : GridScale P δ) (ha : x a ∈ P) (hb : x b ∈ P) :
    f a-f b = ((innerSites P x a b).card+1:ℝ)*δ := by
  have hi (t) (ht : t ∈ Ioo (-b) (-a)) : -t ∈ Ioo a b :=
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hp : PositiveMotion (fun t => f (-t)) (fun t => -v (-t)) (-b) (-a) := by
    refine ⟨hc.comp continuous_neg.continuousOn ?_,?_,fun t ht => neg_pos.mpr (hn _ (hi t ht))⟩
    · intro t ht
      exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
    intro t ht
    have hd : HasDerivAt (fun t : ℝ => -t) (-1) t := (hasDerivAt_id' t).neg
    have hh := (hf _ (hi t ht)).comp t hd
    rw [mul_neg_one] at hh
    exact hh
  have he : innerSites P (fun t => x (-t)) (-b) (-a) = innerSites P x a b := by
    ext q
    rw [mem_innerSites,mem_innerSites]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨_,hi t ht,rfl⟩
    rintro ⟨t,ht,rfl⟩
    exact ⟨-t,⟨neg_lt_neg ht.2,neg_lt_neg ht.1⟩,by rw [neg_neg]⟩
  have hh := h.reverse.length_pos hp (neg_lt_neg hab) hs
    (by rw [neg_neg]; exact hb) (by rw [neg_neg]; exact ha)
  rwa [neg_neg,neg_neg,he] at hh

end CubicArc
end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.CubicArc.unit
#print axioms Orchard.ProjectiveCubic.CubicArc.length_pos
#print axioms Orchard.ProjectiveCubic.CubicArc.length_neg
