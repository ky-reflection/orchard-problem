import Orchard.KMBoundary

/-!
# Extremal values along a matching edge

Fix a point p with ordinary partner q. Every exposed ordinary line at p
gives either the largest or the smallest normalized value at q. This
uses equality in the Kelly–Moser row bound and a third exposed vertex
supplied by the two repeated directions to that ordinary line.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

variable {S : Finset Point} {p q a b d : Point} {l k : Set Point}

theorem Perfect.unique (h : Perfect S) (hp : p ∈ S) (hl : l ∈ ordinaryLines S)
    (hk : k ∈ ordinaryLines S) (hpl : p ∈ l) (hpk : p ∈ k) : l = k := by
  have hl' : l ∈ incidentLines S p 2 := mem_filter.mpr ⟨hl,hpl⟩
  have hk' : k ∈ incidentLines S p 2 := mem_filter.mpr ⟨hk,hpk⟩
  obtain ⟨m,he⟩ := card_eq_one.mp (h p hp)
  rw [he,mem_singleton] at hl' hk'
  exact hl'.trans hk'.symm

theorem Perfect.avoids_partner (h : Perfect S) (hq : q ∈ S)
    (ho : line p q ∈ ordinaryLines S) (hl : l ∈ neighbours S p) : q ∉ l :=
  fun hq' => neighbour_avoids hl ((h.unique hq ho (mem_filter.mp hl).1
    (right_mem_line _ _) hq') ▸ left_mem_line p q)

theorem Perfect.repeats (h : Perfect S) (hp : p ∈ S) (hq : q ∈ S)
    (ho : line p q ∈ ordinaryLines S) (hpq : p ≠ q)
    (ha : a ∈ S) (hpa : p ≠ a) (haq : a ≠ q) : Repeated S p a := by
  rcases ordinary_or_repeated hp ha hpa with e | e
  · have he := h.unique hp ho (mem_filter.mp e).1 (left_mem_line _ _) (mem_filter.mp e).2
    exact ⟨q,hq,hpq.symm,haq.symm,he ▸ right_mem_line p q⟩
  exact e

theorem Perfect.dual_sides (h : Perfect S) (hn : 3 ≤ S.card) (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) (ho : line p q ∈ ordinaryLines S) (hl : l ∈ neighbours S p) :
    ¬ OneSide S p q := by
  have hr := fun {a} => h.repeats (a := a) hp hq ho hpq
  obtain ⟨hl',d,hd,rfl⟩ := mem_filter.mp hl
  have hq' := h.avoids_partner hq ho hl
  have hc := (mem_ordinaryLines.mp hl').2
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (pointsOn S (plane p d)).card by omega)
  have hr' (a : Point) (ha : a ∈ pointsOn S (plane p d)) : Repeated S p a :=
    hr (mem_pointsOn.mp ha).1 (ne_center (mem_pointsOn.mp ha).2)
      (fun e => hq' (e ▸ (mem_pointsOn.mp ha).2))
  have h₃ := three_of_repeated (mem_vertices.mp hd).1 ha hb hab (hr' a ha) (hr' b hb)
  intro hside
  suffices (vertices (dual S p)).card ≤ (neighbours S p).card by
    rw [h.row_eq hn hp] at this
    omega
  apply card_le_card_of_injOn (plane p) _ ((plane_inj p S).mono fun _ hx => (mem_vertices.mp hx).1)
  intro e he
  refine mem_filter.mpr ⟨?_,e,he,rfl⟩
  obtain ⟨he,v,hv⟩ := mem_vertices.mp he
  obtain ⟨hi,hc⟩ := mem_lines.mp (mem_dual.mp he)
  apply mem_ordinaryLines.mpr
  refine ⟨hi,le_antisymm (le_of_not_gt ?_) hc⟩
  intro hgt
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hgt
  have hr'' (u : Point) (hu : u ∈ pointsOn S (plane p e)) :=
    hr (mem_pointsOn.mp hu).1 (ne_center (mem_pointsOn.mp hu).2)
  by_cases ex : x = q
  · subst x
    exact no_three hv hy hz hx hyz hxy.symm hxz.symm (hr'' y hy hxy.symm)
      (hr'' z hz hxz.symm) (.inr hside)
  by_cases ey : y = q
  · subst y
    exact no_three hv hx hz hy hxz hxy hyz.symm (hr'' x hx hxy)
      (hr'' z hz hyz.symm) (.inr hside)
  apply no_three hv hx hy hz hxy hxz hyz (hr'' x hx ex) (hr'' y hy ey)
  by_cases ez : z = q
  · exact .inr (ez.symm ▸ hside)
  exact .inl (hr'' z hz ez)

theorem Perfect.extreme_value (h : Perfect S) (hn : 3 ≤ S.card) (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) (ho : line p q ∈ ordinaryLines S) (hl : plane p d ∈ neighbours S p)
    (hd : d ∈ dual S p) (e : Point) (he : e ∈ dual S p) :
    0 ≤ (1 - dot d (vec p q)) * (dot e (vec p q) - dot d (vec p q)) := by
  have hs := h.dual_sides hn hp hq hpq ho hl
  unfold OneSide at hs
  push Not at hs
  obtain ⟨⟨f,hf,hfq⟩,g,hg,hgq⟩ := hs
  obtain ⟨i, hi, hi'⟩ := exposed_min ⟨d, hd⟩ (vec p q)
  obtain ⟨j, hj, hj'⟩ := exposed_max ⟨d, hd⟩ (vec p q)
  have hiq := lt_of_le_of_lt (hi' g hg) hgq
  have hjq := lt_of_lt_of_le hfq (hj' f hf)
  have hmem (z : Point) (hz : z ∈ vertices (dual S p)) (hzq : dot z (vec p q) ≠ 1) :
      plane p z ∈ neighbours S p := by
    refine mem_filter.mpr ⟨ordinary_if hz ?_, z, hz, rfl⟩
    intro x hx
    obtain ⟨hxs,hx⟩ := mem_pointsOn.mp hx
    exact h.repeats hp hq ho hpq hxs (ne_center hx) (fun e => hzq (mem_plane.mp (e ▸ hx)))
  by_cases hdi : d = i
  · subst d
    exact mul_nonneg (sub_nonneg.mpr hiq.le) (sub_nonneg.mpr (hi' _ he))
  by_cases hdj : d = j
  · subst d
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hjq.le) (sub_nonpos.mpr (hj' _ he))
  have hij : i ≠ j := fun h => (hiq.trans hjq).ne (h ▸ rfl)
  have h₃ : 2 < (neighbours S p).card := two_lt_card.mpr
    ⟨_,hl,_,hmem i hi hiq.ne,_,hmem j hj hjq.ne',
      fun h => hdi (plane_inj p S hd (mem_vertices.mp hi).1 h),
      fun h => hdj (plane_inj p S hd (mem_vertices.mp hj).1 h),
      fun h => hij (plane_inj p S (mem_vertices.mp hi).1 (mem_vertices.mp hj).1 h)⟩
  exact (h₃.ne (h.row_eq hn hp).symm).elim

theorem flipped_line (hpq : p ≠ q) : line q p = line p q :=
  line_unique (l := line q p) ⟨q,p,hpq.symm,rfl⟩
    (right_mem_line _ _) (left_mem_line _ _) hpq

/-- The signed slope of a finite chord when p,q are the axis points at infinity. -/
def slope (p q a b : Point) : ℝ := dot (normal p a b) (vec p q) - 1

theorem slope_area (hp : p ∉ line a b) (q : Point) :
    slope p q a b * area p a b = -area q a b := by
  unfold slope
  linear_combination -normal_value hp q

theorem slope_reciprocal (hp : p ∉ line a b) (hq : q ∉ line a b) :
    slope p q a b * slope q p a b = 1 := by
  apply mul_right_cancel₀ (mul_ne_zero (area_ne_iff.mpr hp) (area_ne_iff.mpr hq))
  rw [mul_mul_mul_comm, slope_area hp, slope_area hq, neg_mul_neg, mul_comm, one_mul]

theorem slope_diff {c : Point} (hp : p ∉ line a b)
    (ha : a ∉ line p q) (hb : b ∉ line p q) :
    slope p q a b * (coord p q c b - coord p q c a) =
      coord q p c b - coord q p c a := by
  apply mul_right_cancel₀ (mul_ne_zero (area_ne_iff.mpr ha) (area_ne_iff.mpr hb))
  have hv := coord_diff (outside_swap ha) (outside_swap hb) c
  rw [area_swap a q p, area_swap b q p, neg_mul_neg, area_cycle q c p,
    area_cycle c p q, area_swap p q c] at hv
  rw [mul_assoc, coord_diff ha hb c, hv, area_swap a p b, ← area_cycle p a b,
    area_swap a q b, ← area_cycle q a b]
  linear_combination -(area p c q) * slope_area hp q

private theorem reciprocal_bound {u v x y : ℝ} (hu : u*v = 1) (hx : x*y = 1)
    (h₁ : 0 ≤ u * (u - x)) (h₂ : 0 ≤ v * (v - y)) (hs : 0 < u*x) : u = x := by
  have hu' := (ne_of_gt hs)
  have hu₀ : u ≠ 0 := left_ne_zero_of_mul hu'
  have hh : 0 ≤ (v * (v-y)) * (u*u*(u*x)) :=
    mul_nonneg h₂ (mul_nonneg (mul_self_nonneg _) hs.le)
  have h₃ : v * (v-y) * (u*u*(u*x)) = -(u*(u-x)) := by
    linear_combination (u*x*(u*v+1) - u*u*x*y)*hu - (u*u)*hx
  rw [h₃, neg_nonneg] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp (le_antisymm hh h₁)).resolve_left hu₀)

variable {x y : Point}

theorem Perfect.slope_bound (h : Perfect S) (hn : 3 ≤ S.card) (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) (ho : line p q ∈ ordinaryLines S) (ha : a ∈ S) (hb : b ∈ S)
    (hl : line a b ∈ neighbours S p) (hx : x ∈ S) (hy : y ∈ S) (hxy : p ∉ line x y) :
    0 ≤ slope p q a b * (slope p q a b - slope p q x y) := by
  have h₀ := neighbour_avoids hl
  have hd := mem_dual_normal ha hb h₀
  have hd' : plane p (normal p a b) ∈ neighbours S p := by rw [plane_normal h₀]; exact hl
  have h' := h.extreme_value hn hp hq hpq ho hd' hd _ (mem_dual_normal hx hy hxy)
  unfold slope
  convert h' using 1
  ring

theorem Perfect.common_slope (h : Perfect S) (hn : 3 ≤ S.card) (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) (ho : line p q ∈ ordinaryLines S) (ha : a ∈ S) (hb : b ∈ S)
    (hl : line a b ∈ neighbours S p) (hl' : line a b ∈ neighbours S q)
    (hx : x ∈ S) (hy : y ∈ S) (hpx : p ∉ line x y) (hqx : q ∉ line x y)
    (hs : 0 < slope p q a b * slope p q x y) : slope p q a b = slope p q x y := by
  have ho' : line q p ∈ ordinaryLines S := by rw [flipped_line hpq]; exact ho
  exact reciprocal_bound (slope_reciprocal (neighbour_avoids hl) (neighbour_avoids hl'))
    (slope_reciprocal hpx hqx) (h.slope_bound hn hp hq hpq ho ha hb hl hx hy hpx)
    (h.slope_bound hn hq hp hpq.symm ho' ha hb hl' hx hy hqx) hs

end Orchard.KM

#print axioms Orchard.KM.Perfect.dual_sides
#print axioms Orchard.KM.Perfect.extreme_value
#print axioms Orchard.KM.Perfect.common_slope
