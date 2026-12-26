import research.phase86.PacketHull

namespace OrchardAudit86.GP.Arc
open Finset Orchard
open scoped Classical
noncomputable section
variable {S T : Finset Point} {a b p z r : Point} {t x y : ℝ}

theorem radial_at (h : a.1 ≠ z.1) : ray z (radial z a) a.1 = a.2 := by
  unfold ray radial
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr h)]
  ring

theorem ray_head (h : a.1 ≠ z.1) : ray a (radial z a) t = ray z (radial z a) t := by
  have e := radial_at h
  unfold ray at *
  linear_combination -e

theorem ray_foot (h : a.1 ≠ b.1) :
    ray b (radial a b) t = ray a (radial a b) t := ray_head h.symm

theorem sandwich {l : ℝ} (ha : a.1 < b.1) (hl : a.1 ≤ x) (hu : x ≤ b.1)
    (va : ray z l a.1 ≤ a.2) (vb : ray z l b.1 ≤ b.2) :
    ray z l x ≤ ray a (radial a b) x := by
  have eq := radial_at ha.ne'
  unfold ray at *
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  have u := mul_le_mul_of_nonneg_left va (sub_nonneg.mpr hu)
  have v := mul_le_mul_of_nonneg_left vb (sub_nonneg.mpr hl)
  linear_combination u + v + (a.1-x)*eq

theorem sandwich' {l : ℝ} (ha : a.1 < b.1) (hl : a.1 ≤ x) (hu : x ≤ b.1)
    (va : a.2 ≤ ray z l a.1) (vb : b.2 ≤ ray z l b.1) :
    ray a (radial a b) x ≤ ray z l x := by
  have eq := radial_at ha.ne'
  unfold ray at *
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  have u := mul_le_mul_of_nonneg_left va (sub_nonneg.mpr hu)
  have v := mul_le_mul_of_nonneg_left vb (sub_nonneg.mpr hl)
  linear_combination u + v - (a.1-x)*eq

theorem ray_le {l u : ℝ} {right : Bool} (ht : if right then z.1 < t else t < z.1)
    (h : if right then l ≤ u else u ≤ l) : ray z l t ≤ ray z u t := by
  cases right
  · exact add_le_add_right (mul_le_mul_of_nonpos_left h (sub_nonpos.mpr (le_of_lt ht))) _
  exact add_le_add_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (le_of_lt ht))) _

theorem chord {right : Bool} (ha : a.1 < b.1)
    (l : a.1 ≤ t) (u : t ≤ b.1) (f : sameSide right z a) (g : sameSide right z b) :
    between (ray z (radial z a) t) (ray z (radial z b) t) (ray a (radial a b) t) := by
  have e : a.1 ≠ z.1 := by unfold sameSide at f; split at f <;> linarith
  have d : b.1 ≠ z.1 := by unfold sameSide at g; split at g <;> linarith
  by_cases h : if right then radial z a ≤ radial z b else radial z b ≤ radial z a
  · have pa := ray_le (t := a.1) (right := right) f h
    have pb := ray_le (t := b.1) (right := right) g h
    rw [radial_at e] at pa
    rw [radial_at d] at pb
    exact .inl ⟨sandwich ha l u (radial_at e).le pb,sandwich' ha l u pa (radial_at d).ge⟩
  have h' : if right then radial z b ≤ radial z a else radial z a ≤ radial z b := by
    split_ifs at * <;> linarith
  have pa := ray_le (t := a.1) (right := right) f h'
  have pb := ray_le (t := b.1) (right := right) g h'
  rw [radial_at e] at pa
  rw [radial_at d] at pb
  exact .inr ⟨sandwich ha l u pa (radial_at d).le,sandwich' ha l u (radial_at e).ge pb⟩

theorem between_split {w t : ℝ} (h : between x y w) :
    between x y t ↔ between w x t ∨ between w y t := by
  unfold between at *
  grind

theorem ray_between (ht : r.1 ≠ z.1) :
    between x y (radial z r) ↔ between (ray z x r.1) (ray z y r.1) r.2 := by
  constructor
  · intro h
    have e := h.along (p := z) (w := r.1)
    rwa [radial_at ht] at e
  intro h
  rw [← radial_at ht] at h
  unfold between ray at h
  simp only [add_le_add_iff_left] at h
  unfold between
  rcases ht.lt_or_gt with e|e
  · have rev (i j : ℝ) (p : (r.1-z.1)*i ≤ (r.1-z.1)*j) : j ≤ i :=
      le_of_not_gt (fun t => p.not_gt (mul_lt_mul_of_neg_left t (sub_neg.mpr e)))
    rcases h with ⟨s,v⟩|⟨s,v⟩
    · exact .inr ⟨rev _ _ v,rev _ _ s⟩
    exact .inl ⟨rev _ _ v,rev _ _ s⟩
  simp only [mul_le_mul_iff_right₀ (sub_pos.mpr e)] at h
  exact h

#print axioms chord
#print axioms ray_between
end
end OrchardAudit86.GP.Arc
