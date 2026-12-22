import Orchard.KMAffine

/-!
# A proposed arc between the two exposed lines of one point

The chart sends uv to infinity. Points p and a are two corners and
p also exposes the ordinary line ab. We derive the strict interior
of the two partners and record the orientation of their two heights.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

structure Frame (S : Finset Point) (u v p a b q : Point) : Prop extends Matching S where
  us : u ∈ S
  vs : v ∈ S
  ps : p ∈ S
  as : a ∈ S
  bs : b ∈ S
  qs : q ∈ S
  uv : u ≠ v
  ab : a ≠ b
  pq : p ≠ q
  ho : line u v ∈ ordinaryLines S
  hf : line a b ∈ ordinaryLines S
  hg : line p q ∈ ordinaryLines S
  puv : line u v ∈ neighbours S p
  auv : line u v ∈ neighbours S a
  pab : line a b ∈ neighbours S p

variable {u v p a b q x y z : Point} {S : Finset Point}

theorem Perfect.opposite (h : Perfect S) (hn : 3 ≤ S.card) (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) (ho : line p q ∈ ordinaryLines S) (hu : u ∈ S) (hv : v ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (hl : line u v ∈ neighbours S p)
    (hk : line a b ∈ neighbours S p) (hne : line u v ≠ line a b) :
    slope p q u v * slope p q a b < 0 := by
  have hs := h.dual_sides hn hp hq hpq ho hl
  unfold OneSide at hs
  push Not at hs
  obtain ⟨⟨f,hf,hfq⟩,g,hg,hgq⟩ := hs
  obtain ⟨i, hi, hi'⟩ := exposed_min ⟨f,hf⟩ (vec p q)
  obtain ⟨j, hj, hj'⟩ := exposed_max ⟨f,hf⟩ (vec p q)
  have hiq := lt_of_le_of_lt (hi' g hg) hgq
  have hjq := lt_of_lt_of_le hfq (hj' f hf)
  have hex (z : Point) (hz : z ∈ vertices (dual S p)) (hzq : dot z (vec p q) ≠ 1) :
      z = normal p u v ∨ z = normal p a b := by
    have hem : plane p z ∈ neighbours S p := by
      refine mem_filter.mpr ⟨ordinary_if hz ?_, z, hz, rfl⟩
      intro x hx
      obtain ⟨hxs,hx⟩ := mem_pointsOn.mp hx
      exact h.repeats hp hq ho hpq hxs (ne_center hx) (fun e => hzq (mem_plane.mp (e ▸ hx)))
    have he : plane p z = line u v ∨ plane p z = line a b := by
      by_contra! e
      have ht : 2 < (neighbours S p).card :=
        two_lt_card.mpr ⟨_,hem,_,hl,_,hk,e.1,e.2,hne⟩
      exact ht.ne (h.row_eq hn hp).symm
    rcases he with he | he
    · exact .inl (plane_inj p S (mem_vertices.mp hz).1
        (mem_dual_normal hu hv (neighbour_avoids hl)) (he.trans (plane_normal (neighbour_avoids hl)).symm))
    exact .inr (plane_inj p S (mem_vertices.mp hz).1
      (mem_dual_normal ha hb (neighbour_avoids hk)) (he.trans (plane_normal (neighbour_avoids hk)).symm))
  unfold slope
  rcases hex i hi hiq.ne with rfl | rfl <;> rcases hex j hj hjq.ne' with rfl | rfl
  · exact (hiq.not_ge hjq.le).elim
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr hiq) (sub_pos.mpr hjq)
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr hjq) (sub_neg.mpr hiq)
  exact (hiq.not_ge hjq.le).elim

namespace Frame
variable (h : Frame S u v p a b q)
include h

theorem flip : Frame S v u p a b q := by
  have he := flipped_line h.uv
  exact ⟨h.toMatching,h.vs,h.us,h.ps,h.as,h.bs,h.qs,h.uv.symm,h.ab,h.pq,
    he.symm ▸ h.ho,h.hf,h.hg,he.symm ▸ h.puv,he.symm ▸ h.auv,h.pab⟩

theorem P : p ∈ exposedAt S (line u v) := mem_filter.mpr ⟨h.ps,h.puv⟩
theorem A : a ∈ exposedAt S (line u v) := mem_filter.mpr ⟨h.as,h.auv⟩
theorem B : b ∈ interior S u v :=
  mem_sdiff.mpr ⟨mem_off.mpr ⟨h.bs,h.perfect.avoids_partner h.bs h.hf h.auv⟩,
    fun e => h.toMatching.no_common h.as h.bs h.ab h.hf h.auv (mem_filter.mp e).2⟩
theorem Q : q ∈ interior S u v :=
  mem_sdiff.mpr ⟨mem_off.mpr ⟨h.qs,h.perfect.avoids_partner h.qs h.hg h.puv⟩,
    fun e => h.toMatching.no_common h.ps h.qs h.pq h.hg h.puv (mem_filter.mp e).2⟩

theorem po : p ∉ line u v := neighbour_avoids h.puv
theorem ao : a ∉ line u v := neighbour_avoids h.auv
theorem bo : b ∉ line u v := (mem_off.mp (mem_sdiff.mp h.B).1).2
theorem qo : q ∉ line u v := (mem_off.mp (mem_sdiff.mp h.Q).1).2
theorem pk : p ∉ line a b := neighbour_avoids h.pab
theorem pa : p ≠ a := fun e => h.pk (e.symm ▸ left_mem_line a b)
theorem bn : b ∉ line p a := by rw [← area_ne_iff, area_cycle]; exact area_ne_iff.mpr h.pk

theorem uk : u ∉ line a b := by
  intro hu
  have he := h.perfect.unique h.us h.ho h.hf (left_mem_line _ _) hu
  exact h.ao (he.symm ▸ left_mem_line a b)

theorem un : u ∉ line p a := by
  intro he
  have hu : u ∈ exposedAt S (line a b) := by
    apply h.toMatching.same_column h.as h.bs h.ab h.hf (mem_filter.mpr ⟨h.ps,h.pab⟩)
      (mem_off.mpr ⟨h.us,h.uk⟩)
    rw [flipped_line h.pa]
    exact he
  exact h.toMatching.no_mutual h.us h.vs h.uv h.ho h.as h.bs h.ab h.hf
    (mem_filter.mp hu).2 h.auv

theorem axis_bounds (hz : z ∈ off S u v) :
    0 ≤ pos u v p a z ∧ pos u v p a z ≤ 1 := by
  have he := exposed_extreme h.us h.uv h.po h.P
  have hf := exposed_extreme h.us h.uv h.po h.A
  have h₀ : coord u v p p = 0 := by rw [coord,area_eq_zero.mpr (right_mem_line _ _),zero_div]
  have hn : coord u v p a ≠ 0 := by
    rw [← value_axis,value_ne h.ao,← area_ne_iff,area_cycle]
    exact area_ne_iff.mpr h.un
  rw [pos,value_axis,value_axis]
  rcases lt_or_gt_of_ne hn with hn | hn
  · rw [le_div_iff_of_neg hn,div_le_iff_of_neg hn,zero_mul,one_mul]
    constructor
    · rcases he with he | he
      · exact (hn.not_ge (h₀ ▸ he _ (exposed_off h.A))).elim
      simpa only [h₀] using he _ hz
    rcases hf with hf | hf
    · exact hf _ hz
    exact (hn.not_ge (h₀ ▸ hf _ (exposed_off h.P))).elim
  rw [le_div_iff₀ hn,div_le_iff₀ hn,zero_mul,one_mul]
  constructor
  · rcases he with he | he
    · simpa only [h₀] using he _ hz
    exact (hn.not_ge (h₀ ▸ he _ (exposed_off h.A))).elim
  rcases hf with hf | hf
  · exact (hn.not_ge (h₀ ▸ hf _ (exposed_off h.P))).elim
  exact hf _ hz

theorem axis_strict (hz : z ∈ interior S u v) :
    0 < pos u v p a z ∧ pos u v p a z < 1 := by
  obtain ⟨c,m,g⟩ := h.toMatching.chart h.us h.vs h.uv h.ho
  have hin := (h.toMatching.inner h.us h.vs h.uv h.ho g).2 z hz
  have ho := (mem_sdiff.mp hz).1
  have ho' := (mem_off.mp ho).2
  have ha : value u v u p a ≠ 0 := by
    rw [value_ne h.ao, ← area_ne_iff, area_cycle]
    exact area_ne_iff.mpr h.un
  have hp : pos u v p a p = 0 := by
    rw [pos,value_axis,coord,area_eq_zero.mpr (right_mem_line _ _),zero_div,zero_div]
  have hn : pos u v p a a = 1 := div_self ha
  obtain ⟨h₁,h₂⟩ := h.axis_bounds ho
  refine ⟨lt_of_le_of_ne h₁ ?_,lt_of_le_of_ne h₂ ?_⟩
  · intro e
    exact (hin _ h.P).1 ((coord_eq_iff (mem_off.mp g.third).2 h.po ho').mpr
      ((pos_eq_line h.po h.ao h.un h.po ho').mp (e.symm.trans hp.symm)))
  intro e
  exact (hin _ h.A).1 ((coord_eq_iff (mem_off.mp g.third).2 h.ao ho').mpr
    ((pos_eq_line h.po h.ao h.un h.ao ho').mp (e.trans hn.symm)))

theorem swap_inner (hz : z ∈ interior S u v) : z ∈ interior S v u := by
  rw [interior,off_swap S v u,flipped_line h.uv]
  exact hz

theorem height_vectors (hz : z ∉ line u v) :
    pos v u p a z = pos u v p a z +
      (pos v u p a b - pos u v p a b) * height u v p a b z :=
  pos_height h.po h.ao h.un h.flip.un h.bo h.bn hz

theorem value_identity (hz : z ∉ line u v) :
    value u v a b z = value u v a b p *
      (1 - pos u v p a z - (1-pos u v p a b)*height u v p a b z) := by
  obtain ⟨k,hk⟩ := value_affine h.po h.ao h.un h.bo h.bn a b
  have h₀ : value u v a b a = 0 := by
    rw [value,area_cycle,area_eq_zero.mpr (left_mem_line _ _),zero_div]
  have h₁ : value u v a b b = 0 := by
    rw [value,area_cycle,area_eq_zero.mpr (right_mem_line _ _),zero_div]
  have h₂ : height u v p a b b = 1 := div_self ((value_ne h.bo).mpr h.bn)
  have he := hk _ hz
  have he' := hk _ h.bo
  rw [h₀,mul_zero,add_zero] at he he'
  rw [h₁,h₂,mul_one] at he'
  linear_combination he - height u v p a b z * he'

theorem height_partner : 0 < height u v p a b q := by
  have he : line u v ≠ line a b := fun e => h.ao (e.symm ▸ left_mem_line _ _)
  have hs := h.perfect.opposite h.three h.ps h.qs h.pq h.hg h.us h.vs h.as h.bs h.puv h.pab he
  have hv := slope_value h.po h.qo h.pk
  rw [h.value_identity h.qo,← mul_assoc] at hv
  have hh : slope p q a b = slope p q u v *
      (1 - pos u v p a q - (1 - pos u v p a b)*height u v p a b q) := by
    apply mul_right_cancel₀ ((value_ne h.po).mpr h.pk)
    rw [hv]
    ring
  rw [hh,← mul_assoc] at hs
  have hneg := neg_of_mul_neg_right hs (mul_self_nonneg _)
  have hpos := lt_of_lt_of_le (sub_pos.mpr (h.axis_strict h.Q).2)
    (sub_neg.mp hneg).le
  exact pos_of_mul_pos_right hpos (sub_nonneg.mpr (h.axis_strict h.B).2.le)

end Frame
end Orchard.KM

#print axioms Orchard.KM.Frame.axis_strict
#print axioms Orchard.KM.Frame.height_partner
