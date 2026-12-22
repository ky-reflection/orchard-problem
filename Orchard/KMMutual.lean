import Orchard.KMCommon

/-!
# No reciprocal exposure between matched ordinary lines

If p is exposed at ab and a is exposed at pq, the shared pencil ap
supplies a third point t that must be a corner in both charts. The
other endpoint b is interior in the pq-chart. Testing the two extremes
a and t on the q-axis and the extreme t on the b-axis then gives three
positive products. Their product is the negative of a square.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

variable {S : Finset Point} {p q x y z a b t : Point}

theorem Matching.same_column (h : Matching S) (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (ho : line p q ∈ ordinaryLines S) (hx : x ∈ exposedAt S (line p q))
    (hy : y ∈ off S p q) (hl : y ∈ line p x) : y ∈ exposedAt S (line p q) := by
  by_contra hne
  obtain ⟨c,m,g⟩ := h.chart hp hq hpq ho
  have hi : y ∈ interior S p q := mem_sdiff.mpr ⟨hy,hne⟩
  have h₀ := ((h.inner hp hq hpq ho g).2 _ hi _ hx).1
  exact h₀ ((coord_eq_iff (mem_off.mp g.third).2
    (mem_off.mp (exposed_off hx)).2 (mem_off.mp hy).2).mpr hl)

theorem axis_product (hp : p ∈ S) (hpq : p ≠ q) (hx : x ∈ exposedAt S (line p q))
    (hy : y ∈ off S p q) (hz : z ∈ off S p q)
    (hxy : area x p y ≠ 0) (hxz : area x p z ≠ 0) :
    0 < area x p y * area y p q * area x p z * area z p q := by
  obtain ⟨d,v,he,hs⟩ := neighbour_support (mem_filter.mp hx).2
  have hp' : p ∈ plane x d := by rw [he]; exact left_mem_line _ _
  have hq' : q ∈ plane x d := by rw [he]; exact right_mem_line _ _
  have h₁ := sense_pos hp (mem_off.mp hy).1 hpq hp' hq' hs hxy
    (by rw [he]; exact (mem_off.mp hy).2)
  have h₂ := sense_pos hp (mem_off.mp hz).1 hpq hp' hq' hs hxz
    (by rw [he]; exact (mem_off.mp hz).2)
  apply pos_of_mul_pos_left _ (sq_nonneg (wedge (vec x p) v * area x p q))
  unfold sense at h₁ h₂
  convert mul_pos h₁ h₂ using 1
  ring

theorem crossed_axes (ht : t ∈ line p a)
    (h₁ : 0 < area t b p * area p b a * area t b q * area q b a)
    (h₂ : 0 < area a q b * area b q p * area a q t * area t q p)
    (h₃ : 0 < area t q b * area b q p * area t q a * area a q p) : False := by
  have he := pluecker p b t q a
  rw [area_swap p t a, area_eq_zero.mpr ht, neg_zero, mul_zero,
    area_swap p t q, area_cycle p q t, area_cycle q t p,
    area_swap p b t, area_cycle p t b, area_cycle p q a, area_cycle q a p] at he
  rw [area_cycle a q b, area_swap t q p] at h₂
  rw [area_swap t q b, area_cycle t q a, area_cycle q a t,
    area_swap a t q, area_swap a q p] at h₃
  have hpos := mul_pos (mul_pos h₁ h₂) h₃
  apply (not_lt_of_ge (neg_nonpos.mpr
    (sq_nonneg (area t b p * area a p q * area t b q * area q b a * area b q p * area a q t))))
  convert hpos using 1
  linear_combination -(area t b p * area a p q * (area t b q)^2 * (area q b a)^2 *
    (area b q p)^2 * (area a q t)^2) * he

theorem Matching.no_mutual (h : Matching S) (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (ho : line p q ∈ ordinaryLines S) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hl : line a b ∈ ordinaryLines S) (h₁ : line a b ∈ neighbours S p)
    (h₂ : line p q ∈ neighbours S a) : False := by
  have ho' : line q p ∈ ordinaryLines S := by rw [flipped_line hpq]; exact ho
  have ha' : a ∈ exposedAt S (line p q) := mem_filter.mpr ⟨ha,h₂⟩
  have hp' : p ∈ exposedAt S (line a b) := mem_filter.mpr ⟨hp,h₁⟩
  obtain ⟨t,ht,hat,htp⟩ := h.perfect.column h.three hp hq hpq ho ha'
  have hts := (mem_filter.mp ht).1
  have hpo := neighbour_avoids h₁
  have hto : t ∉ line a b := by
    intro he
    have hpa : p ≠ a := fun he => hpo (he.symm ▸ left_mem_line a b)
    have ht₁ := line_unique (mem_ordinaryLines.mp hl).1 (left_mem_line _ _) he hat
    have ht₂ := line_unique (l := line p a) ⟨p,a,hpa,rfl⟩ (right_mem_line _ _) htp hat
    exact hpo ((ht₁.trans ht₂.symm).symm ▸ left_mem_line p a)
  have hpa : p ≠ a := fun he => hpo (he.symm ▸ left_mem_line a b)
  have ht' := h.same_column ha hb hab hl hp' (mem_off.mpr ⟨hts,hto⟩)
    (show t ∈ line a p by rw [flipped_line hpa]; exact htp)
  have hqo := h.perfect.avoids_partner hq ho h₁
  have hbo := h.perfect.avoids_partner hb hl h₂
  have hbn : b ∉ exposedAt S (line p q) := fun e =>
    h.no_common ha hb hab hl h₂ (mem_filter.mp e).2
  have hqbs : b ∈ off S q p := mem_off.mpr ⟨hb,outside_swap hbo⟩
  rw [← flipped_line hpq] at ha' ht hbn
  have htqb : area t q b ≠ 0 := by
    rw [area_swap t q b, neg_ne_zero, area_cycle t b q, area_cycle b q t,
      ne_eq, area_eq_zero]
    exact fun he => hbn (h.same_column hq hp hpq.symm ho' ht hqbs he)
  have htqa : area t q a ≠ 0 := by
    rw [← area_cycle, ne_eq, area_eq_zero]
    intro he
    have htpa := line_unique (l := line p a) ⟨_,_,hpa,rfl⟩ (right_mem_line _ _) htp hat
    have hqt : q ∈ line p a := by rw [htpa]; exact he
    have hqpa := line_unique (l := line p a) ⟨_,_,hpa,rfl⟩ (left_mem_line _ _) hqt hpq
    exact neighbour_avoids h₂ (hqpa ▸ right_mem_line p a)
  have htbp : area t b p ≠ 0 := by
    rw [area_cycle, area_cycle, ne_eq, area_eq_zero]
    intro he
    have hpt : p ≠ t := fun e => (mem_off.mp (exposed_off ht)).2 (e ▸ right_mem_line q p)
    have hpt' := line_unique (l := line p a) ⟨_,_,hpa,rfl⟩ (left_mem_line _ _) htp hpt
    rw [← hpt'] at he
    exact (area_ne_iff.mpr hpo) (area_eq_zero.mpr he)
  rw [← flipped_line hab] at ht'
  apply crossed_axes htp
  · exact axis_product hb hab.symm ht' (mem_off.mpr ⟨hp,outside_swap hpo⟩)
      (mem_off.mpr ⟨hq,outside_swap hqo⟩) htbp
      (by rw [area_swap,neg_ne_zero]; exact htqb)
  · exact axis_product hq hpq.symm ha' hqbs (exposed_off ht)
      (by rw [area_cycle,area_swap,neg_ne_zero]; exact area_ne_iff.mpr hqo)
      (by rw [area_cycle,area_cycle,area_swap,neg_ne_zero]; exact htqa)
  exact axis_product hq hpq.symm ht hqbs (exposed_off ha') htqb htqa

end Orchard.KM

#print axioms Orchard.KM.Matching.no_mutual
