import Orchard.KMExposed
import Orchard.EditPoints

/-!
# Changing a point on a radial line

For a point p and an old point a, call its direction repeated if there
is a third old point r on pa. Replacing a by r in a line through b
produces a new coefficient pair through b. Its value at a depends on
the radial replacement, independently of the other endpoint b.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

def Repeated (S : Finset Point) (p a : Point) : Prop :=
  ∃ r ∈ S, r ≠ p ∧ r ≠ a ∧ r ∈ line p a

variable {S : Finset Point} {p a b d e r : Point}

theorem ordinary_or_repeated (hp : p ∈ S) (ha : a ∈ S) (hne : p ≠ a) :
    line p a ∈ incidentLines S p 2 ∨ Repeated S p a := by
  by_cases h : Repeated S p a
  · exact Or.inr h
  left
  apply (mem_incidentLines (by decide : 2 ≤ 2)).mpr
  refine ⟨⟨⟨p, a, hne, rfl⟩, ?_⟩, left_mem_line _ _⟩
  have he : pointsOn S (line p a) = {p,a} := by
    ext r
    rw [mem_pointsOn, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hr,hl⟩
      by_contra! hn
      exact h ⟨r, hr, hn.1, hn.2, hl⟩
    · rintro (rfl | rfl)
      · exact ⟨hp, left_mem_line _ _⟩
      · exact ⟨ha, right_mem_line _ _⟩
  rw [he]
  simp [hne]

theorem ne_center (ha : a ∈ plane p d) : p ≠ a := fun h => outside p d (h.symm ▸ ha)

theorem radial_value (hr : r ∈ plane p d) (hr' : r ∈ plane p e)
    (h : r ∈ line p a) : dot d (vec p a) = dot e (vec p a) := by
  have hz : wedge (vec p r) (vec p a) = 0 := by
    change area p r a = 0
    rw [area_swap, area_eq_zero.mpr h, neg_zero]
  have hu : wedge (vec p r) (d.2, -d.1) = -1 := by
    have hh := mem_plane.mp hr
    simp only [dot, wedge] at hh ⊢
    linear_combination -hh
  have he := transfer hr hr' (vec p a) (d.2, -d.1)
  rw [hu, hz] at he
  linarith

theorem replacement (ha : a ∈ plane p d) (hb : b ∈ plane p d) (hne : a ≠ b)
    (hbs : b ∈ S) (hr : r ∈ S) (hrp : r ≠ p) (hra : r ≠ a) (hl : r ∈ line p a) :
    ∃ e ∈ dual S p, e ≠ d ∧ b ∈ plane p e ∧ r ∈ plane p e ∧ dot e (vec p a) ≠ 1 := by
  have hn : p ∉ line b r := by
    rw [← area_ne_iff, area_swap, neg_ne_zero, ne_eq, area_eq_zero]
    have hpr := line_unique (l := line p a) ⟨p, a, ne_center ha, rfl⟩
      (left_mem_line _ _) hl hrp.symm
    rw [← hpr, ← area_eq_zero]
    exact area_ne ha hb hne
  have hrd : r ∉ plane p d := by
    intro h
    exact area_ne ha h hra.symm (area_eq_zero.mpr hl)
  let e := normal p b r
  have he : plane p e = line b r := plane_normal hn
  have hbe : b ∈ plane p e := by rw [he]; exact left_mem_line _ _
  have hre : r ∈ plane p e := by rw [he]; exact right_mem_line _ _
  have hed : e ≠ d := fun h => hrd (h ▸ hre)
  exact ⟨e, mem_dual_normal hbs hr hn, hed, hbe, hre,
    fun h => hed (plane_unique (mem_plane.mpr h) hbe ha hb hne)⟩

/-- A repeated endpoint and a second endpoint on a normalized line
give two distinct points of the coefficient set. -/
theorem another (ha : a ∈ plane p d) (hb : b ∈ plane p d) (hne : a ≠ b)
    (hbs : b ∈ S) (h : Repeated S p a) :
    ∃ e ∈ dual S p, e ≠ d ∧ b ∈ plane p e ∧ dot e (vec p a) ≠ 1 := by
  obtain ⟨r, hr, hrp, hra, hl⟩ := h
  obtain ⟨e, he, hne', hbe, _, hea⟩ := replacement ha hb hne hbs hr hrp hra hl
  exact ⟨e, he, hne', hbe, hea⟩

/-- Two repeated endpoints force the coefficient set to have full
affine span. In particular at least three vertices are exposed. -/
theorem three_of_repeated (hd : d ∈ dual S p)
    (ha : a ∈ pointsOn S (plane p d)) (hb : b ∈ pointsOn S (plane p d))
    (hne : a ≠ b) (ha' : Repeated S p a) (hb' : Repeated S p b) :
    3 ≤ (vertices (dual S p)).card := by
  obtain ⟨has, ha⟩ := mem_pointsOn.mp ha
  obtain ⟨hbs, hb⟩ := mem_pointsOn.mp hb
  obtain ⟨e, he, _, hbe, hea⟩ := another ha hb hne hbs ha'
  obtain ⟨f, hf, _, haf, hfb⟩ := another hb ha hne.symm has hb'
  apply three_vertices
  intro u hu
  by_cases hv : dot d u = dot e u
  · by_cases hw : dot d u = dot f u
    · exfalso
      have he₀ := transfer hb hbe (vec p a) u
      have hf₀ := transfer ha haf (vec p b) u
      rw [hv, sub_self, zero_mul, mem_plane.mp ha] at he₀
      rw [hw, sub_self, zero_mul, mem_plane.mp hb] at hf₀
      have h₁ := (mul_eq_zero.mp he₀).resolve_left (sub_ne_zero.mpr hea.symm)
      have h₂ := (mul_eq_zero.mp hf₀).resolve_left (sub_ne_zero.mpr hfb.symm)
      have h₃ := area_ne ha hb hne
      apply hu
      apply Prod.ext <;> apply mul_left_cancel₀ h₃ <;> simp only [area, wedge] at h₁ h₂ ⊢
      · linear_combination (vec p b).1*h₂ - (vec p a).1*h₁
      · linear_combination (vec p b).2*h₂ - (vec p a).2*h₁
    · exact ⟨d, hd, f, hf, hw⟩
  · exact ⟨d, hd, e, he, hv⟩

end Orchard.KM

#print axioms Orchard.KM.replacement
#print axioms Orchard.KM.three_of_repeated
