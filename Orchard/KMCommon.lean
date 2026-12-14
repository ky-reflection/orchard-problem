import Orchard.KMExtremal

/-!
# Disjoint lists of exposed lines at the ends of a matching edge

In the matched chart, a common neighbour would be simultaneously
extremal in slope and reciprocal slope. Every chord of the same sign
would then have to have this very slope. The two cells in any interior
column give two different slopes of the required sign from one of the
corners on a boundary column.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

/-- The perfect-matching case beyond the six-point complete quadrangle. -/
structure Matching (S : Finset Point) : Prop where
  perfect : Perfect S
  small : highLines S = ∅
  large : 6 < S.card

variable {S : Finset Point} {p q a b c x y : Point}

theorem Matching.three (h : Matching S) : 3 ≤ S.card := by
  have := h.large
  omega

theorem Matching.leaf (h : Matching S) (hp : p ∈ S) : p ∈ leaves S :=
  mem_filter.mpr ⟨hp,(ordinary_degree_eq hp h.small).symm.trans (h.perfect _ hp)⟩

theorem Matching.chart (h : Matching S) (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (ho : line p q ∈ ordinaryLines S) : ∃ c m, PairedGrid S p q c m := by
  have hc := h.perfect.count
  have hn := h.large
  obtain ⟨c,g⟩ := from_leaf_pair (m := (ordinaryLines S).card - 1)
    (h.leaf hp) (h.leaf hq) hpq ho (by omega) (by omega)
  exact ⟨c,_,g⟩

theorem Matching.inner (h : Matching S) (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (ho : line p q ∈ ordinaryLines S) {m : ℕ} (g : PairedGrid S p q c m) :
    Doubled (interior S p q) (coord p q c) ∧
    ∀ x ∈ interior S p q, ∀ y ∈ exposedAt S (line p q),
      coord p q c x ≠ coord p q c y ∧ coord q p c x ≠ coord q p c y := by
  have hs : exposedAt S (line p q) ⊆ off S p q := fun _ hx => exposed_off hx
  have hc := h.perfect.column_eq h.three ho
  have he (x : Point) (hx : x ∈ exposedAt S (line p q)) :=
    exposed_extremes hp hq hpq (mem_off.mp g.third).2 hx
  have h₁ := doubled_remove_corners g.rows hs hc fun x hx => (he x hx).1
  have h₂ := doubled_remove_corners g.columns hs hc fun x hx => (he x hx).2
  exact ⟨h₁.1, fun x hx y hy => ⟨h₁.2 x hx y hy,h₂.2 x hx y hy⟩⟩

/-- The two corners of a boundary column. -/
theorem Perfect.column (h : Perfect S) (hn : 3 ≤ S.card) (hp : p ∈ S)
    (hq : q ∈ S) (hpq : p ≠ q) (ho : line p q ∈ ordinaryLines S)
    (hx : x ∈ exposedAt S (line p q)) :
    ∃ y ∈ exposedAt S (line p q), x ≠ y ∧ y ∈ line p x := by
  have hp' : p ∈ pointsOn S (line p q) := mem_pointsOn.mpr ⟨hp,left_mem_line _ _⟩
  have hq' : q ∈ pointsOn S (line p q) := mem_pointsOn.mpr ⟨hq,right_mem_line _ _⟩
  let i := corner S (line p q) p q x
  have hm : (i.1,!i.2) ∈ (exposedAt S (line p q)).image (corner S (line p q) p q) := by
    rw [h.four_corners hn ho hp' hq' hpq]
    exact mem_univ _
  obtain ⟨y,hy,he⟩ := mem_image.mp hm
  refine ⟨y,hy,?_,on_pencil_of_equal_slot hp' hq' hpq hx hy (congrArg Prod.fst he).symm⟩
  rintro rfl
  have he' : i.2 = !i.2 := congrArg Prod.snd he
  cases hi : i.2 <;> simp [hi] at he'

theorem Matching.boundary_column (h : Matching S) (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) (ho : line p q ∈ ordinaryLines S) (hc : c ∉ line p q) :
    ∃ a ∈ exposedAt S (line p q), ∃ b ∈ exposedAt S (line p q),
      coord p q c a = coord p q c b ∧ coord q p c a < coord q p c b := by
  have hc' := h.perfect.column_eq h.three ho
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (exposedAt S (line p q)).card by omega)
  obtain ⟨y,hy,hne,hl⟩ := h.perfect.column h.three hp hq hpq ho hx
  have hxo := exposed_off hx
  have hyo := exposed_off hy
  have he := ((coord_eq_iff hc (mem_off.mp hxo).2 (mem_off.mp hyo).2).mpr hl).symm
  have hne' : coord q p c x ≠ coord q p c y :=
    fun e => hne (grid_inj hc S hxo hyo (Prod.ext he e))
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact ⟨x,hx,y,hy,he,hlt⟩
  exact ⟨y,hy,x,hx,he.symm,hlt⟩

theorem Matching.inner_column (h : Matching S) (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (ho : line p q ∈ ordinaryLines S) {m : ℕ} (g : PairedGrid S p q c m) :
    ∃ x ∈ interior S p q, ∃ y ∈ interior S p q,
      coord p q c x = coord p q c y ∧ coord q p c x ≠ coord q p c y := by
  have hc := (h.perfect.interior_grid h.three hpq ho g).1
  have ho' := off_card S p q
  rw [(mem_ordinaryLines.mp ho).2,g.size] at ho'
  have hn := h.large
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (interior S p q).card by omega)
  have hd := (h.inner hp hq hpq ho g).1 _ hz
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (hd.symm ▸ (by decide : 1 < 2))
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have he := hx'.trans hy'.symm
  exact ⟨x,hx,y,hy,he,fun e => hne (g.distinct (mem_sdiff.mp hx).1
    (mem_sdiff.mp hy).1 (Prod.ext he e))⟩

theorem coord_ne_line (hc : c ∉ line p q) (hx : x ∉ line p q)
    (hy : y ∉ line p q) (he : coord p q c y ≠ coord p q c x) : p ∉ line x y := by
  rw [← area_ne_iff, ne_eq, area_eq_zero]
  exact mt (coord_eq_iff hc hx hy).mpr he

theorem Perfect.common_chord (h : Perfect S) (hn : 3 ≤ S.card) (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) (ho : line p q ∈ ordinaryLines S) (ha : a ∈ S) (hb : b ∈ S)
    (hl : line a b ∈ neighbours S p) (hl' : line a b ∈ neighbours S q)
    (hc : c ∉ line p q) (hx : x ∈ off S p q) (hy : y ∈ off S p q)
    (hs : 0 < (coord q p c y - coord q p c x) *
      (slope p q a b * (coord p q c y - coord p q c x))) :
    coord q p c y - coord q p c x = slope p q a b * (coord p q c y - coord p q c x) := by
  obtain ⟨hx,hx'⟩ := mem_off.mp hx
  obtain ⟨hy,hy'⟩ := mem_off.mp hy
  have he := sub_ne_zero.mp (right_ne_zero_of_mul (right_ne_zero_of_mul hs.ne'))
  have hf := sub_ne_zero.mp (left_ne_zero_of_mul hs.ne')
  have hpx := coord_ne_line hc hx' hy' he
  have hqx := coord_ne_line (outside_swap hc) (outside_swap hx') (outside_swap hy') hf
  have h₁ := slope_diff (c := c) hpx hx' hy'
  have h₂ : 0 < slope p q a b * slope p q x y := by
    rw [← h₁, mul_mul_mul_comm, mul_comm (slope p q x y)] at hs
    exact pos_of_mul_pos_left hs (mul_self_nonneg _)
  rw [h.common_slope hn hp hq hpq ho ha hb hl hl' hx hy hpx hqx h₂,h₁]

variable {l : Set Point}

theorem Matching.no_common (h : Matching S) (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (ho : line p q ∈ ordinaryLines S) (hl : l ∈ neighbours S p) (hl' : l ∈ neighbours S q) :
    False := by
  have hi := mem_ordinaryLines.mp (mem_filter.mp hl).1
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (pointsOn S l).card by omega)
  obtain ⟨ha,ha'⟩ := mem_pointsOn.mp ha
  obtain ⟨hb,hb'⟩ := mem_pointsOn.mp hb
  rw [line_unique hi.1 ha' hb' hab] at hl hl'
  obtain ⟨c,m,g⟩ := h.chart hp hq hpq ho
  have hc := (mem_off.mp g.third).2
  obtain ⟨u,hu,v,hv,huv,hlt⟩ := h.boundary_column hp hq hpq ho hc
  obtain ⟨x,hx,y,hy,hxy,hne⟩ := h.inner_column hp hq hpq ho g
  have hin := (h.inner hp hq hpq ho g).2
  have hxo := (mem_sdiff.mp hx).1
  have hyo := (mem_sdiff.mp hy).1
  have hlu : ∀ w ∈ interior S p q, coord q p c u < coord q p c w := by
    intro w hw
    rcases (exposed_extremes hp hq hpq hc hu).2 with he | he
    · exact lt_of_le_of_ne (he w (mem_sdiff.mp hw).1) (hin w hw u hu).2.symm
    exact (hlt.not_ge (he v (exposed_off hv))).elim
  have hlv : ∀ w ∈ interior S p q, coord q p c w < coord q p c v := by
    intro w hw
    rcases (exposed_extremes hp hq hpq hc hv).2 with he | he
    · exact (hlt.not_ge (he u (exposed_off hu))).elim
    exact lt_of_le_of_ne (he w (mem_sdiff.mp hw).1) (hin w hw v hv).2
  have hs := left_ne_zero_of_mul (show slope p q a b * slope q p a b ≠ 0 by
    rw [slope_reciprocal (neighbour_avoids hl) (neighbour_avoids hl')]
    exact one_ne_zero)
  have hn := mul_ne_zero hs (sub_ne_zero.mpr (hin x hx u hu).1)
  have HH := fun {z w} => h.perfect.common_chord (x := z) (y := w)
    h.three hp hq hpq ho ha hb hl hl' hc
  apply hne
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · rw [huv] at hneg
    have hx' := HH (exposed_off hv) hxo
      (mul_pos_of_neg_of_neg (sub_neg.mpr (hlv _ hx)) hneg)
    rw [hxy] at hneg hx'
    have hy' := HH (exposed_off hv) hyo
      (mul_pos_of_neg_of_neg (sub_neg.mpr (hlv _ hy)) hneg)
    exact sub_left_injective (hx'.trans hy'.symm)
  have hx' := HH (exposed_off hu) hxo (mul_pos (sub_pos.mpr (hlu _ hx)) hpos)
  rw [hxy] at hpos hx'
  have hy' := HH (exposed_off hu) hyo (mul_pos (sub_pos.mpr (hlu _ hy)) hpos)
  exact sub_left_injective (hx'.trans hy'.symm)

end Orchard.KM

#print axioms Orchard.KM.Matching.no_common
