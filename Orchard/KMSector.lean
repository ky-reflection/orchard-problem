import Orchard.KMSupport

/-!
# The two axis partners of b

In the chart with ab at infinity, the heights of q and any non-diagonal
interior point have the same sign in the projection from a. Translating
back puts each axis partner of b at height strictly larger than one.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM.Frame
variable {S : Finset Point} {u v p a b q x : Point} (h : Frame S u v p a b q)
include h

theorem partner_sign : value u v a b q * value u v a b p < 0 := by
  have he : line u v ≠ line a b := fun e => h.ao (e.symm ▸ left_mem_line _ _)
  have hs := h.perfect.opposite h.three h.ps h.qs h.pq h.hg h.us h.vs h.as h.bs h.puv h.pab he
  have hv := slope_value h.po h.qo h.pk
  have hn := mul_neg_of_neg_of_pos hs (sq_pos_of_ne_zero ((value_ne h.po).mpr h.pk))
  apply neg_of_mul_neg_left _ (sq_nonneg (slope p q u v))
  convert hn using 1
  linear_combination -(slope p q u v * value u v a b p) * hv

theorem sign_compare (hx : x ∈ interior S u v) (hx' : x ∉ line p a)
    (hxk : x ∉ line a b) :
    0 < value u v p a q * value u v p a x * (value u v a b q * value u v a b x) := by
  have hq' := (height_ne h.qo h.bo h.bn).mp h.height_partner.ne'
  have hqk := h.perfect.avoids_partner h.qs h.hg h.pab
  obtain ⟨hxs,hxo⟩ := mem_off.mp (mem_sdiff.mp hx).1
  have he := axis_product h.as h.ab (mem_filter.mpr ⟨h.ps,h.pab⟩)
    (mem_off.mpr ⟨h.qs,hqk⟩) (mem_off.mpr ⟨hxs,hxk⟩)
    (show area p a q ≠ 0 by rw [ne_eq,area_eq_zero]; exact hq')
    (show area p a x ≠ 0 by rw [ne_eq,area_eq_zero]; exact hx')
  rw [← area_cycle q p a, ← area_cycle x p a] at he
  apply pos_of_mul_pos_left _ (sq_nonneg (area q u v * area x u v))
  have h₁ := area_ne_iff.mpr h.qo
  have h₂ := area_ne_iff.mpr hxo
  unfold value
  convert he using 1
  field_simp

theorem sector (hx : x ∈ interior S u v) (hx' : x ∉ line p a)
    (hxk : x ∉ line a b) :
    1 - pos u v p a x < (1-pos u v p a b) * height u v p a b x := by
  have hxo := (mem_off.mp (mem_sdiff.mp hx).1).2
  have hx₁ := lt_of_le_of_ne (h.nonnegative hx) ((height_ne hxo h.bo h.bn).mpr hx').symm
  have h₁ : 0 < value u v p a q * value u v p a x := by
    have hh := mul_pos (mul_pos h.height_partner hx₁)
      (sq_pos_of_ne_zero ((value_ne h.bo).mpr h.bn))
    unfold height at hh
    rw [sq, mul_mul_mul_comm, div_mul_cancel₀ _ ((value_ne h.bo).mpr h.bn),
      div_mul_cancel₀ _ ((value_ne h.bo).mpr h.bn)] at hh
    exact hh
  have h₂ := pos_of_mul_pos_right (h.sign_compare hx hx' hxk) h₁.le
  have h₃ := mul_neg_of_neg_of_pos h.partner_sign h₂
  rw [mul_mul_mul_comm] at h₃
  have h₄ := neg_of_mul_neg_right h₃ (mul_self_nonneg _)
  rw [h.value_identity hxo,← mul_assoc] at h₄
  exact sub_neg.mp (neg_of_mul_neg_right h₄ (mul_self_nonneg _))

theorem axis_partner (hx : x ∈ off S u v) (hxb : x ≠ b)
    (he : pos u v p a x = pos u v p a b) :
    1 < height u v p a b x := by
  have hx' := (mem_off.mp hx).2
  have hi : x ∈ interior S u v := by
    refine mem_sdiff.mpr ⟨hx,?_⟩
    intro hx₁
    have hr := (pos_eq_line h.po h.ao h.un hx' h.bo).mp he.symm
    exact (mem_sdiff.mp h.B).2 (h.toMatching.same_column h.us h.vs h.uv h.ho hx₁
      (mem_sdiff.mp h.B).1 hr)
  have hr := (pos_eq_line h.po h.ao h.un h.bo hx').mp he
  have hub : u ≠ b := fun e => h.bo (e ▸ left_mem_line _ _)
  have hxe := line_unique (l := line u b) ⟨_,_,hub,rfl⟩ (right_mem_line _ _) hr hxb.symm
  have hxk : x ∉ line a b := by
    intro hem
    have hk := line_unique (mem_ordinaryLines.mp h.hf).1 (right_mem_line _ _) hem hxb.symm
    exact h.uk ((hxe.trans hk.symm) ▸ left_mem_line u b)
  have hxp : x ∉ line p a := by
    intro hxp
    have hx₁ := h.toMatching.same_column h.as h.bs h.ab h.hf
      (mem_filter.mpr ⟨h.ps,h.pab⟩) (mem_off.mpr ⟨(mem_off.mp hx).1,hxk⟩)
      (show x ∈ line a p by rw [flipped_line h.pa]; exact hxp)
    have hk : line b a ∈ ordinaryLines S := by rw [flipped_line h.ab]; exact h.hf
    rw [← flipped_line h.ab] at hx₁
    have hu := h.toMatching.same_column h.bs h.as h.ab.symm hk hx₁
      (mem_off.mpr ⟨h.us,outside_swap h.uk⟩) (hxe ▸ left_mem_line u b)
    rw [flipped_line h.ab] at hu
    exact h.toMatching.no_mutual h.us h.vs h.uv h.ho h.as h.bs h.ab h.hf
      (mem_filter.mp hu).2 h.auv
  have ht := h.sector hi hxp hxk
  rw [he] at ht
  exact (lt_mul_iff_one_lt_right (sub_pos.mpr (h.axis_strict h.B).2)).mp ht

end Orchard.KM.Frame

#print axioms Orchard.KM.Frame.axis_partner
