import Orchard.KMGraph
import Mathlib.Tactic.FieldSimp

/-!
# Affine line values in a matched chart

With uv sent to infinity, a line rs is represented by the affine
function z ↦ [zrs]/[zuv]. A coordinate X takes the values 0 and 1 at
two corners p and a. We record the decomposition into a linear
interpolation on pa and a multiple of the height above pa.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

def value (u v r s z : Point) : ℝ := area z r s / area z u v

def pos (u v p a z : Point) : ℝ := value u v u p z / value u v u p a

def height (u v p a b z : Point) : ℝ := value u v p a z / value u v p a b

variable {p q a b u v x y z r s : Point} {S : Finset Point}

theorem value_axis (u v p z : Point) : value u v u p z = coord u v p z := by
  rw [value, coord,area_cycle z u p,area_cycle z u v]

theorem value_ne (hz : z ∉ line u v) : value u v r s z ≠ 0 ↔ z ∉ line r s := by
  rw [value, div_ne_zero_iff]
  exact ⟨fun h => area_ne_iff.mp h.1,fun h => ⟨area_ne_iff.mpr h,area_ne_iff.mpr hz⟩⟩

theorem area_basis (u p a r s z : Point) :
    area z r s * area u p a = area z p a * area u r s +
      area z a u * area p r s + area z u p * area a r s := by
  simp only [area, wedge, vec]
  ring

theorem value_decomp (hp : p ∉ line u v) (ha : a ∉ line u v)
    (hu : u ∉ line p a) (hz : z ∉ line u v) (r s : Point) :
    value u v r s z = (1-pos u v p a z) * value u v r s p +
      pos u v p a z * value u v r s a + (area u r s / area u p a) * value u v p a z := by
  have hp' := area_ne_iff.mpr hp
  have ha' := area_ne_iff.mpr ha
  have hu' := area_ne_iff.mpr hu
  have hz' := area_ne_iff.mpr hz
  have h₁ := area_basis u p a r s z
  have h₂ := area_basis u p a u v z
  have he : area u u v = 0 := area_eq_zero.mpr (by simp [Collinear])
  rw [he,mul_zero,zero_add] at h₂
  unfold pos value
  rw [area_cycle a u p]
  field_simp
  linear_combination (area p u v) * h₁ - (area p r s) * h₂

theorem value_affine (hp : p ∉ line u v) (ha : a ∉ line u v) (hu : u ∉ line p a)
    (hb : b ∉ line u v) (hb' : b ∉ line p a) (r s : Point) :
    ∃ k : ℝ, ∀ z ∉ line u v, value u v r s z = (1-pos u v p a z)*value u v r s p +
      pos u v p a z*value u v r s a + k*height u v p a b z := by
  refine ⟨area u r s / area u p a * value u v p a b, ?_⟩
  intro z hz
  rw [value_decomp hp ha hu hz, height, mul_assoc, mul_div_cancel₀ _ ((value_ne hb).mpr hb')]

theorem height_ne (hz : z ∉ line u v) (hb : b ∉ line u v) (hb' : b ∉ line p a) :
    height u v p a b z ≠ 0 ↔ z ∉ line p a := by
  rw [height, div_ne_zero_iff, value_ne hz, value_ne hb, and_iff_left hb']

theorem value_swap (u v r s z : Point) : value v u r s z = -value u v r s z := by
  rw [value, value, area_swap z v u, div_neg_eq_neg_div]

theorem height_swap (u v p a b z : Point) :
    height v u p a b z = height u v p a b z := by
  rw [height, height, value_swap u v p a z, value_swap u v p a b, neg_div_neg_eq]

theorem pos_height (hp : p ∉ line u v) (ha : a ∉ line u v)
    (hu : u ∉ line p a) (hv : v ∉ line p a) (hb : b ∉ line u v) (hb' : b ∉ line p a)
    (hz : z ∉ line u v) :
    pos v u p a z = pos u v p a z +
      (pos v u p a b - pos u v p a b) * height u v p a b z := by
  have h₀ : value u v v p p = 0 := by
    rw [value,area_eq_zero.mpr (left_mem_line p v),zero_div]
  have h₁ : value u v v p a ≠ 0 := by
    rw [value_ne ha,← area_ne_iff,area_cycle]
    exact area_ne_iff.mpr hv
  have h₂ : height u v p a b b = 1 := div_self ((value_ne hb).mpr hb')
  obtain ⟨k,hk⟩ := value_affine hp ha hu hb hb' v p
  have hb₁ := hk b hb
  have hz₁ := hk z hz
  rw [h₀,mul_zero,zero_add,h₂,mul_one] at hb₁
  rw [h₀,mul_zero,zero_add] at hz₁
  change value v u v p z / value v u v p a = pos u v p a z +
    (value v u v p b / value v u v p a - pos u v p a b) * height u v p a b z
  rw [value_swap u v v p z,value_swap u v v p b,
    value_swap u v v p a,neg_div_neg_eq,neg_div_neg_eq]
  field_simp
  linear_combination hz₁ - height u v p a b z * hb₁

theorem pos_eq_coord (ha : a ∉ line u v) (hu : u ∉ line p a) :
    pos u v p a x = pos u v p a y ↔ coord u v p x = coord u v p y := by
  have h : value u v u p a ≠ 0 := by
    rw [value_ne ha,← area_ne_iff,area_cycle]
    exact area_ne_iff.mpr hu
  rw [pos,pos,div_left_inj₀ h,value_axis,value_axis]

theorem pos_eq_line (hp : p ∉ line u v) (ha : a ∉ line u v) (hu : u ∉ line p a)
    (hx : x ∉ line u v) (hy : y ∉ line u v) :
    pos u v p a y = pos u v p a x ↔ y ∈ line u x :=
  (pos_eq_coord ha hu).trans (coord_eq_iff hp hx hy)

theorem slope_value (hp : p ∉ line u v) (hq : q ∉ line u v) (hp' : p ∉ line x y) :
    slope p q x y * value u v x y p = slope p q u v * value u v x y q := by
  unfold value
  have h₀ := area_ne_iff.mpr hp
  have h₁ := area_ne_iff.mpr hq
  field_simp
  linear_combination (area q u v)*(slope_area hp' q) - (area q x y)*(slope_area hp q)

theorem Perfect.value_bound (h : Perfect S) (hn : 3 ≤ S.card) (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) (ho : line p q ∈ ordinaryLines S) (hu : u ∈ S) (hv : v ∈ S)
    (hl : line u v ∈ neighbours S p) (hx : x ∈ S) (hy : y ∈ S) :
    0 ≤ value u v x y p * (value u v x y p - value u v x y q) := by
  have hp' := neighbour_avoids hl
  have hq' := h.avoids_partner hq ho hl
  by_cases he : p ∈ line x y
  · have h₀ : area p x y = 0 := by rw [area_cycle, area_eq_zero]; exact he
    rw [value,h₀,zero_div,zero_mul]
  have hs := slope_value hp' hq' he
  have h₀ := left_ne_zero_of_mul (show slope p q u v * slope q p u v ≠ 0 by
    rw [slope_reciprocal hp' hq']; exact one_ne_zero)
  have hh := mul_nonneg (h.slope_bound hn hp hq hpq ho hu hv hl hx hy he)
    (sq_nonneg (value u v x y p))
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero h₀)
  convert hh using 1
  linear_combination slope p q u v * value u v x y p * hs

end Orchard.KM

#print axioms Orchard.KM.value_affine
#print axioms Orchard.KM.pos_height
#print axioms Orchard.KM.Perfect.value_bound
