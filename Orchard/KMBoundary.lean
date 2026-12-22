import Orchard.SmallGrid

/-!
# The exposed points are the boundary corners of the paired chart

The two Boolean slots have an order-theoretic meaning. In either ruling
an exposed point has minimum or maximum coordinate. At a perfect matching
the four exposed points therefore consume the two extreme rows and the
two extreme columns, leaving a smaller paired support.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

def Extreme (T : Finset Point) (f : Point → ℝ) (p : Point) : Prop :=
  (∀ q ∈ T, f p ≤ f q) ∨ (∀ q ∈ T, f q ≤ f p)

variable {S : Finset Point} {a b c p q : Point}

theorem exposed_off (hp : p ∈ exposedAt S (line a b)) : p ∈ off S a b :=
  mem_off.mpr ⟨(mem_filter.mp hp).1, neighbour_avoids (mem_filter.mp hp).2⟩

theorem exposed_extreme (ha : a ∈ S) (hab : a ≠ b) (hc : c ∉ line a b)
    (hp : p ∈ exposedAt S (line a b)) : Extreme (off S a b) (coord a b c) p := by
  have hp' := (mem_off.mp (exposed_off hp)).2
  obtain ⟨d,v,he,hs⟩ := neighbour_support (mem_filter.mp hp).2
  have ha' : a ∈ plane p d := by rw [he]; exact left_mem_line _ _
  have hb' : b ∈ plane p d := by rw [he]; exact right_mem_line _ _
  let k := -wedge (vec p a) v * area a c b
  have h₀ (q : Point) (hq : q ∈ off S a b) (hne : coord a b c q ≠ coord a b c p) :
      0 < k * (coord a b c q - coord a b c p) := by
    obtain ⟨hqs, hq'⟩ := mem_off.mp hq
    have hn : area p a q ≠ 0 := by
      rw [area_cycle, area_swap, neg_ne_zero, ne_eq, area_eq_zero]
      exact mt (coord_eq_iff hc hp' hq').mpr hne
    have hv := sense_pos ha hqs hab ha' hb' hs hn (he.symm ▸ hq')
    have hj : area a c b ≠ 0 := by
      rw [area_swap, neg_ne_zero, ← area_cycle]
      exact area_ne_iff.mpr hc
    have hh := mul_pos hv (sq_pos_of_ne_zero hj)
    apply pos_of_mul_pos_left _
      (sq_nonneg (area p a b * area q a b))
    rw [sq, ← mul_assoc, mul_assoc k, coord_diff hp' hq' c]
    unfold sense at hh
    unfold k
    convert hh using 1
    ring
  rcases le_total 0 k with hk | hk
  · left
    intro q hq
    by_contra! h
    exact (sub_pos.mp (pos_of_mul_pos_right (h₀ q hq h.ne) hk)).not_gt h
  · right
    intro q hq
    by_contra! h
    exact (h₀ q hq h.ne').not_ge (mul_nonpos_of_nonpos_of_nonneg hk (sub_nonneg.mpr h.le))

theorem exposed_extremes (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hc : c ∉ line a b)
    (hp : p ∈ exposedAt S (line a b)) :
    Extreme (off S a b) (coord a b c) p ∧ Extreme (off S a b) (coord b a c) p := by
  refine ⟨exposed_extreme ha hab hc hp, ?_⟩
  rw [off_swap S a b]
  have he := line_unique (l := line a b) ⟨a,b,hab,rfl⟩
    (right_mem_line _ _) (left_mem_line _ _) hab.symm
  exact exposed_extreme hb hab.symm (outside_swap hc) (he ▸ hp)

variable {T E : Finset Point} {f : Point → ℝ}

theorem extreme_values_le_two (hE : E ⊆ T) (h : ∀ p ∈ E, Extreme T f p) :
    (E.image f).card ≤ 2 := by
  by_cases he : E.Nonempty
  · obtain ⟨a, ha, hl⟩ := E.exists_min_image f he
    obtain ⟨b, hb, hu⟩ := E.exists_max_image f he
    have hs : E.image f ⊆ {f a, f b} := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      rw [mem_insert, mem_singleton]
      rcases h p hp with h | h
      · exact .inl (le_antisymm (h a (hE ha)) (hl p hp))
      · exact .inr (le_antisymm (hu p hp) (h b (hE hb)))
    exact (card_le_card hs).trans card_le_two
  · simp [not_nonempty_iff_eq_empty.mp he]

/-- Four extreme cells in a doubled projection fill two fibres. -/
theorem doubled_remove_corners (hT : Doubled T f) (hE : E ⊆ T) (hc : E.card = 4)
    (h : ∀ p ∈ E, Extreme T f p) :
    Doubled (T \ E) f ∧ (∀ p ∈ T \ E, ∀ q ∈ E, f p ≠ f q) := by
  let B := T.filter fun p => f p ∈ E.image f
  have hsub : E ⊆ B := fun p hp => mem_filter.mpr ⟨hE hp, mem_image_of_mem f hp⟩
  have hcard : B.card ≤ (E.image f).card * 2 := by
    have hm : Set.MapsTo f ↑B ↑(E.image f) := fun _ hp => (mem_filter.mp hp).2
    rw [card_eq_sum_card_fiberwise hm]
    apply le_trans _ (sum_const_nat (s := E.image f) (f := fun _ => 2) (fun _ _ => rfl)).le
    apply sum_le_sum
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    rw [← hT p (hE hp)]
    exact card_le_card (filter_subset_filter _ (filter_subset _ _))
  have heq : E = B := eq_of_subset_of_card_le hsub (by
    have := extreme_values_le_two hE h
    omega)
  have hne (p : Point) (hp : p ∈ T \ E) (q : Point) (hq : q ∈ E) : f p ≠ f q := by
    intro he
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
    apply hn
    rw [heq]
    exact mem_filter.mpr ⟨hp, mem_image.mpr ⟨q,hq,he.symm⟩⟩
  refine ⟨?_, hne⟩
  intro p hp
  rw [← hT p (mem_sdiff.mp hp).1]
  congr 1
  ext q
  simp only [mem_filter, mem_sdiff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,fun hq => hne p hp q hq h.2.symm⟩,h.2⟩⟩

def interior (S : Finset Point) (a b : Point) :=
  off S a b \ exposedAt S (line a b)

theorem Perfect.interior_grid {m : ℕ} (h : Perfect S) (hn : 3 ≤ S.card)
    (hab : a ≠ b) (hl : line a b ∈ ordinaryLines S) (g : PairedGrid S a b c m) :
    (interior S a b).card = 2*m - 4 ∧
    Doubled (interior S a b) (coord a b c) ∧ Doubled (interior S a b) (coord b a c) ∧
    ((interior S a b).image (coord a b c)).card = m-2 ∧
    ((interior S a b).image (coord b a c)).card = m-2 := by
  have hs : exposedAt S (line a b) ⊆ off S a b := fun _ hp => exposed_off hp
  have hc := h.column_eq hn hl
  have he (p : Point) (hp : p ∈ exposedAt S (line a b)) :=
    exposed_extremes g.first g.second hab (mem_off.mp g.third).2 hp
  have h₁ := (doubled_remove_corners g.rows hs hc fun p hp => (he p hp).1).1
  have h₂ := (doubled_remove_corners g.columns hs hc fun p hp => (he p hp).2).1
  have h₃ : (interior S a b).card = 2*m - 4 := by rw [interior, card_sdiff_of_subset hs,
    g.size, hc]
  refine ⟨h₃, h₁, h₂, ?_, ?_⟩
  · unfold interior at h₃ ⊢
    rw [h₁.count] at h₃
    omega
  · unfold interior at h₃ ⊢
    rw [h₂.count] at h₃
    omega

end Orchard.KM

#print axioms Orchard.KM.exposed_extremes
#print axioms Orchard.KM.doubled_remove_corners
#print axioms Orchard.KM.Perfect.interior_grid
