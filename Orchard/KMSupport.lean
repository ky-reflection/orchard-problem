import Orchard.KMRays

/-!
# The support obstruction for a diagonal

Suppose a point x has negative height. At an interior point furthest
on this side of pa the other points y,z on the two rays must be
strictly between the endpoints. The chord yz would take opposite
signs at x and at both p and a. The two nonnegative exposure products
exclude that sign pattern.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

private theorem positive_support {P A X Q B k w wq wb hx hq : ℝ}
    (hp : 0 < P) (ha : 0 < A) (hn : X < 0) (hw : 0 < w) (hw' : w < 1)
    (hwq : 0 < wq) (hwb : wb < 1) (hneg : hx < 0) (hpos : 0 < hq)
    (ex : X = (1-w)*P + w*A + k*hx)
    (eq : Q = (1-wq)*P + wq*A + k*hq)
    (eb : B = (1-wb)*P + wb*A + k*1)
    (ep : 0 ≤ P*(P-Q)) (ea : 0 ≤ A*(A-B)) : False := by
  have hk : 0 < k := by
    by_contra! h
    have he := add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hw'.le) hp.le)
      (mul_nonneg hw.le ha.le)) (mul_nonneg_of_nonpos_of_nonpos h hneg.le)
    exact hn.not_ge (ex.symm ▸ he)
  have hpq := nonneg_of_mul_nonneg_right ep hp
  have hab := nonneg_of_mul_nonneg_right ea ha
  rcases le_total P A with h | h
  · have ht := mul_nonneg hwq.le (sub_nonneg.mpr h)
    linarith only [eq,ht,mul_pos hk hpos,hpq]
  have ht := mul_nonneg (sub_nonneg.mpr hwb.le) (sub_nonneg.mpr h)
  linarith only [eb,ht,hk,hab]

private theorem support_sign {P A X Q B k w wy wz wq wb hx hq : ℝ}
    (hp : P ≠ 0) (hw : 0 < w) (hw' : w < 1)
    (hy : 0 < wy) (hy' : wy < w) (hz : w < wz) (hz' : wz < 1)
    (hwq : 0 < wq) (hwb : wb < 1) (hneg : hx < 0) (hpos : 0 < hq)
    (ey : (w-wy)*P + wy*X = 0) (ez : (wz-w)*A + (1-wz)*X = 0)
    (ex : X = (1-w)*P + w*A + k*hx)
    (eq : Q = (1-wq)*P + wq*A + k*hq)
    (eb : B = (1-wb)*P + wb*A + k*1)
    (ep : 0 ≤ P*(P-Q)) (ea : 0 ≤ A*(A-B)) : False := by
  have hf : ∀ p₀ x₀ t s : ℝ, 0 < p₀ → 0 < t → 0 < s → t*p₀+s*x₀ = 0 → x₀ < 0 := by
    intro u v t s hu ht hs he
    by_contra! h
    exact (add_pos_of_pos_of_nonneg (mul_pos ht hu) (mul_nonneg hs.le h)).ne' he
  rcases lt_or_gt_of_ne hp with hp | hp
  · have hx₀ := hf (-P) (-X) (w-wy) wy (neg_pos.mpr hp) (sub_pos.mpr hy') hy
      (by linear_combination -ey)
    have ha₀ := hf X A (1-wz) (wz-w) (neg_neg_iff_pos.mp hx₀) (sub_pos.mpr hz')
      (sub_pos.mpr hz) (by linear_combination ez)
    exact positive_support (k := -k) (Q := -Q) (B := -B)
      (neg_pos.mpr hp) (neg_pos.mpr ha₀) hx₀ hw hw' hwq hwb hneg hpos
      (by linear_combination -ex) (by linear_combination -eq) (by linear_combination -eb)
      (by convert ep using 1; ring) (by convert ea using 1; ring)
  have hx₀ := hf P X (w-wy) wy hp (sub_pos.mpr hy') hy ey
  have ha₀ := hf (-X) (-A) (1-wz) (wz-w) (neg_pos.mpr hx₀) (sub_pos.mpr hz')
    (sub_pos.mpr hz) (by linear_combination -ez)
  exact positive_support hp (neg_neg_iff_pos.mp ha₀) hx₀ hw hw' hwq hwb hneg hpos
    ex eq eb ep ea

namespace Frame
variable {S : Finset Point} {u v p a b q x y z : Point} (h : Frame S u v p a b q)
include h

theorem chord_excludes (hx : x ∈ interior S u v) (hy : y ∈ interior S u v)
    (hz : z ∈ interior S u v) (hxy : y ∈ line p x) (hxz : z ∈ line a x)
    (hy' : pos u v p a y < pos u v p a x) (hz' : pos u v p a x < pos u v p a z)
    (hneg : height u v p a b x < 0) : False := by
  have hxo := (mem_off.mp (mem_sdiff.mp hx).1).2
  have hyo := (mem_off.mp (mem_sdiff.mp hy).1).2
  have hzo := (mem_off.mp (mem_sdiff.mp hz).1).2
  have hys := (mem_off.mp (mem_sdiff.mp hy).1).1
  have hzs := (mem_off.mp (mem_sdiff.mp hz).1).1
  have hx' := (height_ne hxo h.bo h.bn).mp hneg.ne
  have hpx : p ≠ x := fun e => hx' (e ▸ left_mem_line p a)
  have hax : a ≠ x := fun e => hx' (e ▸ right_mem_line p a)
  have hpy : p ≠ y := fun e => (mem_sdiff.mp hy).2 (e ▸ h.P)
  have hzx : z ≠ x := fun e => hz'.ne (e ▸ rfl)
  have hp₀ : p ∉ line y z := by
    intro he
    have hyz : y ≠ z := fun e => (hy'.trans hz').ne (e ▸ rfl)
    have h₁ := line_unique (l := line y z) ⟨_,_,hyz,rfl⟩ he (left_mem_line _ _) hpy
    have h₂ := line_unique (l := line p x) ⟨_,_,hpx,rfl⟩ (left_mem_line _ _) hxy hpy
    have hz₁ : z ∈ line p x := (h₁.trans h₂.symm) ▸ right_mem_line y z
    have h₃ := line_unique (l := line p x) ⟨_,_,hpx,rfl⟩ hz₁ (right_mem_line _ _) hzx
    have h₄ := line_unique (l := line a x) ⟨_,_,hax,rfl⟩ hxz (right_mem_line _ _) hzx
    have hp₁ : p ∈ line a x := (h₃.trans h₄.symm) ▸ left_mem_line p x
    exact (area_ne_iff.mpr (show p ∉ line a x by
      rw [← area_ne_iff,ne_eq,area_eq_zero]; exact hx')) (by
        rw [area_cycle,area_eq_zero]; exact hp₁)
  obtain ⟨k,hk⟩ := value_affine h.po h.ao h.un h.bo h.bn y z
  have hp₁ := h.perfect.value_bound h.three h.ps h.qs h.pq h.hg h.us h.vs h.puv hys hzs
  have ha₁ := h.perfect.value_bound h.three h.as h.bs h.ab h.hf h.us h.vs h.auv hys hzs
  have h₁ := hk _ hyo
  have h₂ := hk _ hzo
  have h₃ := hk _ hxo
  have he₁ : value u v y z y = 0 := by
    rw [value,area_cycle,area_eq_zero.mpr (left_mem_line _ _),zero_div]
  have he₂ : value u v y z z = 0 := by
    rw [value,area_cycle,area_eq_zero.mpr (right_mem_line _ _),zero_div]
  rw [he₁] at h₁
  rw [he₂] at h₂
  have hb₁ : height u v p a b b = 1 := div_self ((value_ne h.bo).mpr h.bn)
  have hb₂ := hk _ h.bo
  rw [hb₁] at hb₂
  apply support_sign ((value_ne h.po).mpr hp₀) (h.axis_strict hx).1 (h.axis_strict hx).2
    (h.axis_strict hy).1 hy' hz' (h.axis_strict hz).2 (h.axis_strict h.Q).1
    (h.axis_strict h.B).2 hneg h.height_partner _ _ h₃ (hk _ h.qo) hb₂ hp₁ ha₁
  · linear_combination pos u v p a y * h₃ - pos u v p a x * h₁ + k * h.ray_p hx hy hxy hx'
  linear_combination (1-pos u v p a z) * h₃ - (1-pos u v p a x) * h₂ +
    k * h.ray_a hx hz hxz hx'

theorem nonnegative (hz : z ∈ interior S u v) : 0 ≤ height u v p a b z := by
  by_contra! hn
  obtain ⟨x,hx,hmin⟩ := (interior S u v).exists_min_image (height u v p a b) ⟨z,hz⟩
  have hneg := lt_of_le_of_lt (hmin z hz) hn
  have hxo := (mem_off.mp (mem_sdiff.mp hx).1).2
  have hxs := (mem_off.mp (mem_sdiff.mp hx).1).1
  have hx' := (height_ne hxo h.bo h.bn).mp hneg.ne
  have hpx : p ≠ x := fun e => hx' (e ▸ left_mem_line p a)
  have hax : a ≠ x := fun e => hx' (e ▸ right_mem_line p a)
  have hxq : x ≠ q := fun e => hneg.not_ge (e.symm ▸ h.height_partner.le)
  have hxb : x ≠ b := by
    intro e
    have he : height u v p a b b = 1 := div_self ((value_ne h.bo).mpr h.bn)
    rw [e,he] at hneg
    exact one_pos.not_gt hneg
  obtain ⟨r,hr,hrp,hrx,hl⟩ := h.perfect.repeats h.ps h.qs h.hg h.pq hxs hpx hxq
  obtain ⟨s,hs,hsa,hsx,hk⟩ := h.perfect.repeats h.as h.bs h.hf h.ab hxs hax hxb
  have hi := h.toMatching.inner_ray h.us h.vs h.uv h.ho h.P h.A h.un h.flip.un hx hx'
    hr hrp.symm hl
  have hj := h.toMatching.inner_ray h.us h.vs h.uv h.ho h.A h.P (outside_swap h.un)
    (outside_swap h.flip.un) hx (outside_swap hx') hs hsa.symm hk
  have hir := h.ray_p hx hi hl hx'
  have hjs := h.ray_a hx hj hk hx'
  have hi' : height u v p a b x < height u v p a b r := by
    refine lt_of_le_of_ne (hmin _ hi) ?_
    intro e
    rw [← e] at hir
    exact hrx (h.pos_height_inj (mem_sdiff.mp hi).1 (mem_sdiff.mp hx).1
      (mul_right_cancel₀ hneg.ne hir) e.symm)
  have hj' : height u v p a b x < height u v p a b s := by
    refine lt_of_le_of_ne (hmin _ hj) ?_
    intro e
    rw [← e] at hjs
    exact hsx (h.pos_height_inj (mem_sdiff.mp hj).1 (mem_sdiff.mp hx).1
      (sub_right_injective (mul_right_cancel₀ hneg.ne hjs)) e.symm)
  apply h.chord_excludes hx hi hj hl hk _ _ hneg
  · have he := mul_lt_mul_of_pos_left hi' (h.axis_strict hx).1
    rw [← hir] at he
    by_contra! hle
    exact he.not_ge (mul_le_mul_of_nonpos_right hle hneg.le)
  have he := mul_lt_mul_of_pos_left hj' (sub_pos.mpr (h.axis_strict hx).2)
  rw [← hjs] at he
  by_contra! hle
  exact he.not_ge (mul_le_mul_of_nonpos_right (sub_le_sub_left hle 1) hneg.le)

end Frame
end Orchard.KM

#print axioms Orchard.KM.Frame.chord_excludes
#print axioms Orchard.KM.Frame.nonnegative
