import Orchard.KMLocal

/-!
# An ordinary line is exposed at at most four originals

The two endpoints give two binary choices. For a fixed endpoint a,
if two exterior originals p,q are not collinear with a, the associated
choices must be opposite. Agreeing at both ends would force p = q.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

/-- Signed separation of p and q in the direction of the first
endpoint, with factors clearing both projective denominators. -/
def sense (a b p q : Point) : ℝ := area p a q * area p a b * area q a b

def slot (S : Finset Point) (l : Set Point) (a p : Point) : Bool :=
  decide (∃ d v, plane p d = l ∧ Supports (dual S p) d v ∧ wedge (vec p a) v < 0)

variable {S : Finset Point} {p q a b d v : Point} {l : Set Point}

theorem sense_swap (a b p q : Point) : sense a b q p = -sense a b p q := by
  unfold sense
  rw [area_cycle q a p, area_cycle a p q, area_swap p q a]
  ring

theorem sense_pos (ha : a ∈ S) (hq : q ∈ S) (hab : a ≠ b)
    (ha' : a ∈ plane p d) (hb' : b ∈ plane p d) (hs : Supports (dual S p) d v)
    (hn : area p a q ≠ 0) (hout : q ∉ plane p d) :
    0 < -wedge (vec p a) v * sense a b p q := by
  have hh := area_ne_iff.mp hn
  let e := normal p a q
  have he : e ∈ dual S p := mem_dual_normal ha hq hh
  have heq : plane p e = line a q := plane_normal hh
  have haq : a ∈ plane p e := by rw [heq]; exact left_mem_line _ _
  have hqq : q ∈ plane p e := by rw [heq]; exact right_mem_line _ _
  have hed : e ≠ d := fun h => hout (h ▸ hqq)
  have ht := sign_transfer hs he hed ha' haq hn
  rw [mem_plane.mp hqq] at ht
  have hp := area_ne ha' hb' hab
  have hpos := mul_pos ht (sq_pos_of_ne_zero hp)
  unfold sense
  rw [← normal_value (area_ne_iff.mp hp) q, normal_of_plane ha' hb' hab]
  unfold side at hpos
  convert hpos using 1
  ring

theorem neighbour_support (hl : l ∈ neighbours S p) :
    ∃ d v, plane p d = l ∧ Supports (dual S p) d v := by
  obtain ⟨_, d, hd, he⟩ := mem_filter.mp hl
  obtain ⟨_, v, hv⟩ := mem_vertices.mp hd
  exact ⟨d, v, he, hv⟩

theorem neighbour_avoids (hl : l ∈ neighbours S p) : p ∉ l := by
  obtain ⟨d, _, rfl, _⟩ := neighbour_support hl
  exact outside _ _

theorem slot_iff (ha : a ∈ S) (hq : q ∈ S) (hab : a ≠ b)
    (ha' : a ∈ l) (hb' : b ∈ l) (hl : l ∈ neighbours S p)
    (hn : area p a q ≠ 0) (hout : q ∉ l) :
    slot S l a p = true ↔ 0 < sense a b p q := by
  rw [slot, decide_eq_true_eq]
  constructor
  · rintro ⟨d, v, rfl, hs, hv⟩
    exact pos_of_mul_pos_right (sense_pos ha hq hab ha' hb' hs hn hout)
      (neg_nonneg.mpr hv.le)
  · intro h
    obtain ⟨d, v, rfl, hs⟩ := neighbour_support hl
    exact ⟨d, v, rfl, hs, neg_pos.mp
      (pos_of_mul_pos_left (sense_pos ha hq hab ha' hb' hs hn hout) h.le)⟩

theorem slot_equal (ha : a ∈ S) (hab : a ≠ b) (ha' : a ∈ l) (hb' : b ∈ l)
    (hp : p ∈ S) (hq : q ∈ S) (hl : l ∈ neighbours S p) (hl' : l ∈ neighbours S q)
    (he : slot S l a p = slot S l a q) : area p a q = 0 := by
  by_contra hn
  have hn' : area q a p ≠ 0 := by
    rw [area_cycle q a p, area_cycle a p q, area_swap p q a, neg_ne_zero]
    exact hn
  have h₁ := slot_iff ha hq hab ha' hb' hl hn (neighbour_avoids hl')
  have h₂ := slot_iff ha hp hab ha' hb' hl' hn' (neighbour_avoids hl)
  rw [he, h₂, sense_swap] at h₁
  have hh : IsLine l := (mem_ordinaryLines.mp (mem_filter.mp hl).1).1
  have hpl := neighbour_avoids hl
  have hql := neighbour_avoids hl'
  rw [line_unique hh ha' hb' hab] at hpl hql
  have hs : sense a b p q ≠ 0 := mul_ne_zero
    (mul_ne_zero hn (area_ne_iff.mpr hpl)) (area_ne_iff.mpr hql)
  rcases lt_or_gt_of_ne hs with h | h
  · exact h.not_gt (h₁.mp (neg_pos.mpr h))
  · exact h.not_gt (neg_pos.mp (h₁.mpr h))

theorem column_bound (hl : l ∈ ordinaryLines S) :
    (S.filter fun p => l ∈ neighbours S p).card ≤ 4 := by
  obtain ⟨hi, hc⟩ := mem_ordinaryLines.mp hl
  obtain ⟨a, ha, b, hb, hn⟩ := one_lt_card.mp (show 1 < (pointsOn S l).card by omega)
  obtain ⟨ha, ha'⟩ := mem_pointsOn.mp ha
  obtain ⟨hb, hb'⟩ := mem_pointsOn.mp hb
  let f := fun p => (slot S l a p, slot S l b p)
  have hj : Set.InjOn f ↑(S.filter fun p => l ∈ neighbours S p) := by
    intro p hp q hq he
    obtain ⟨hp, hl₁⟩ := mem_filter.mp hp
    obtain ⟨hq, hl₂⟩ := mem_filter.mp hq
    have h₁ := slot_equal ha hn ha' hb' hp hq hl₁ hl₂ (congrArg Prod.fst he)
    have h₂ := slot_equal hb hn.symm hb' ha' hp hq hl₁ hl₂ (congrArg Prod.snd he)
    rw [area_swap, neg_eq_zero, area_eq_zero] at h₁ h₂
    by_contra hpq
    have hx := line_unique (l := line p q) ⟨p, q, hpq, rfl⟩ h₁ h₂ hn
    have hh := (line_unique hi ha' hb' hn).trans hx.symm
    exact neighbour_avoids hl₁ (hh.symm ▸ left_mem_line p q)
  have h := card_le_card_of_injOn f (t := univ) (fun _ _ => mem_univ _) hj
  exact h.trans (by decide)

end Orchard.KM

#print axioms Orchard.KM.sense_pos
#print axioms Orchard.KM.column_bound
