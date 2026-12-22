import Orchard.Projection

/-!
# Normalized lines for the Kelly–Moser bound

At a fixed original point p, every spanned line avoiding p has a
unique equation d · (x − p) = 1. We use the finite set of these
coefficient pairs in place of a subdivision of the projective plane.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

def vec (p a : Point) : Point := (a.1 - p.1, a.2 - p.2)

def dot (d v : Point) : ℝ := d.1*v.1 + d.2*v.2

def wedge (x y : Point) : ℝ := x.1*y.2 - x.2*y.1

def area (p a b : Point) : ℝ := wedge (vec p a) (vec p b)

def plane (p d : Point) : Set Point := {x | dot d (vec p x) = 1}

def normal (p a b : Point) : Point :=
  ((b.2 - a.2) / area p a b, (a.1 - b.1) / area p a b)

def dual (S : Finset Point) (p : Point) : Finset Point :=
  (S.offDiag.filter fun z => p ∉ line z.1 z.2).image fun z => normal p z.1 z.2

variable {S : Finset Point} {p q a b d e : Point} {l : Set Point}

theorem area_eq_zero : area p a b = 0 ↔ b ∈ line p a := by
  simp only [area, wedge, vec, sub_eq_zero, mem_line, Collinear]

theorem area_swap (p a b : Point) : area p a b = -area p b a := by
  unfold area wedge
  ring

theorem area_cycle (p a b : Point) : area p a b = area a b p := by
  simp only [area, wedge, vec]
  ring

theorem area_ne_iff : area p a b ≠ 0 ↔ p ∉ line a b := by
  rw [area_cycle, ne_eq, area_eq_zero]

theorem mem_plane : a ∈ plane p d ↔ dot d (vec p a) = 1 := Iff.rfl

theorem outside (p d : Point) : p ∉ plane p d := by
  simp [mem_plane, dot, vec]

theorem normal_value (h : p ∉ line a b) (q : Point) :
    (1 - dot (normal p a b) (vec p q)) * area p a b = area q a b := by
  have hn := area_ne_iff.mpr h
  simp only [normal, dot, vec, sub_mul, add_mul,
    mul_right_comm (_ / area p a b) _ (area p a b), div_mul_cancel₀ _ hn]
  simp only [area, wedge, vec]
  ring

theorem plane_normal (h : p ∉ line a b) : plane p (normal p a b) = line a b := by
  ext q
  rw [mem_plane, eq_comm, ← sub_eq_zero]
  have hn := area_ne_iff.mpr h
  rw [← mul_eq_zero_iff_right hn, normal_value h, area_cycle, area_eq_zero]

theorem plane_isLine (h : a ∈ plane p d) : IsLine (plane p d) := by
  have hn : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra! hh
    simp [mem_plane, dot, hh] at h
  apply isLine_iff_linear.mpr
  refine ⟨d.1, d.2, 1 + dot d p, hn, ?_⟩
  ext q
  rw [mem_plane, mem_linearLine]
  simp only [dot, vec]
  constructor <;> intro he <;> linear_combination he

theorem plane_eq (ha : a ∈ plane p d) (hb : b ∈ plane p d) (h : a ≠ b) :
    plane p d = line a b := line_unique (plane_isLine ha) ha hb h

theorem area_ne (ha : a ∈ plane p d) (hb : b ∈ plane p d) (h : a ≠ b) :
    area p a b ≠ 0 := by
  rw [area_ne_iff, ← plane_eq ha hb h]
  exact outside _ _

theorem plane_unique (ha : a ∈ plane p d) (hb : b ∈ plane p d)
    (ha' : a ∈ plane p e) (hb' : b ∈ plane p e) (h : a ≠ b) : d = e := by
  have hn := area_ne ha hb h
  simp only [mem_plane, dot, vec] at ha hb ha' hb'
  apply Prod.ext <;> apply mul_left_cancel₀ hn <;> simp only [area, wedge, vec]
  · linear_combination (b.2 - p.2)*(ha - ha') - (a.2 - p.2)*(hb - hb')
  · linear_combination (a.1 - p.1)*(hb - hb') - (b.1 - p.1)*(ha - ha')

theorem normal_of_plane (ha : a ∈ plane p d) (hb : b ∈ plane p d) (h : a ≠ b) :
    normal p a b = d := by
  have hn := area_ne_iff.mp (area_ne ha hb h)
  exact plane_unique (by rw [plane_normal hn]; exact left_mem_line _ _)
    (by rw [plane_normal hn]; exact right_mem_line _ _) ha hb h

theorem mem_dual_normal (ha : a ∈ S) (hb : b ∈ S) (h : p ∉ line a b) :
    normal p a b ∈ dual S p := by
  have hn : a ≠ b := by
    intro he
    apply h
    simp [he, Collinear]
  exact mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha, hb, hn⟩, h⟩, rfl⟩

theorem mem_dual : d ∈ dual S p ↔ plane p d ∈ lines S := by
  constructor
  · intro hd
    obtain ⟨⟨a,b⟩, h, rfl⟩ := mem_image.mp hd
    obtain ⟨hab, he⟩ := mem_filter.mp h
    change p ∉ line a b at he
    rw [plane_normal he]
    exact mem_image.mpr ⟨(a,b), hab, rfl⟩
  · intro hd
    obtain ⟨a, ha, b, hb, hn⟩ := one_lt_card.mp (mem_lines.mp hd).2
    obtain ⟨ha, ha'⟩ := mem_pointsOn.mp ha
    obtain ⟨hb, hb'⟩ := mem_pointsOn.mp hb
    rw [← normal_of_plane ha' hb' hn]
    exact mem_dual_normal ha hb (area_ne_iff.mp (area_ne ha' hb' hn))

theorem plane_inj (p : Point) (S : Finset Point) : Set.InjOn (plane p) ↑(dual S p) := by
  intro d hd e _ he
  obtain ⟨a, ha, b, hb, hn⟩ := one_lt_card.mp (mem_lines.mp (mem_dual.mp hd)).2
  have ha' := (mem_pointsOn.mp ha).2
  have hb' := (mem_pointsOn.mp hb).2
  exact plane_unique ha' hb' (he ▸ ha') (he ▸ hb') hn

/-- Both differences of coefficient vectors annihilate the radial
direction to an endpoint. This identity transports the sign of a
supporting functional to any other test direction. -/
theorem transfer (ha : a ∈ plane p d) (ha' : a ∈ plane p e) (u v : Point) :
    (dot d u - dot e u) * wedge (vec p a) v =
      (dot d v - dot e v) * wedge (vec p a) u := by
  have he := (mem_plane.mp ha).trans (mem_plane.mp ha').symm
  simp only [dot, wedge] at he ⊢
  linear_combination (u.1*v.2 - u.2*v.1) * he

end Orchard.KM

#print axioms Orchard.KM.mem_dual
#print axioms Orchard.KM.transfer
