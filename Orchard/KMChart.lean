import Orchard.KMEquality

/-!
# Sending two axis points to infinity

The two coordinates are ratios of oriented areas. All denominators
are discharged on the complement of the chosen line. Ordinary and
triple axis lines use the same coordinate map.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

def coord (a b c p : Point) : ℝ := area a c p / area a b p

def grid (a b c p : Point) : Point := (coord a b c p, coord b a c p)

def off (S : Finset Point) (a b : Point) : Finset Point := S.filter (· ∉ line a b)

variable {S : Finset Point} {a b c p q r : Point}

theorem off_card (S : Finset Point) (a b : Point) :
    (pointsOn S (line a b)).card + (off S a b).card = S.card :=
  card_filter_add_card_filter_not (s := S) (fun p => p ∈ line a b)

theorem mem_off : p ∈ off S a b ↔ p ∈ S ∧ p ∉ line a b := mem_filter

theorem outside_swap (h : p ∉ line a b) : p ∉ line b a := by
  rw [← area_ne_iff, area_swap, neg_ne_zero]
  exact area_ne_iff.mpr h

theorem off_swap (S : Finset Point) (a b : Point) : off S a b = off S b a := by
  ext p
  simp only [mem_off]
  exact and_congr_right fun _ => ⟨outside_swap, outside_swap⟩

theorem pluecker (p a b q r : Point) :
    area p a q * area p b r - area p b q * area p a r = area p a b * area p q r := by
  simp only [area, wedge]
  ring

theorem coord_diff (hp : p ∉ line a b) (hq : q ∉ line a b) (c : Point) :
    (coord a b c q - coord a b c p) * (area p a b * area q a b) =
      area a c b * area p a q := by
  have h₁ : area a b p ≠ 0 := by rw [← area_cycle]; exact area_ne_iff.mpr hp
  have h₂ : area a b q ≠ 0 := by rw [← area_cycle]; exact area_ne_iff.mpr hq
  rw [coord, coord, area_cycle p a b, area_cycle q a b, sub_mul, mul_comm (area a b p),
    ← mul_assoc, div_mul_cancel₀ _ h₂, mul_comm (area a b q), ← mul_assoc,
    div_mul_cancel₀ _ h₁, area_cycle p a q, area_swap a q p]
  linear_combination -pluecker a c b p q

theorem coord_eq_iff (hc : c ∉ line a b) (hp : p ∉ line a b) (hq : q ∉ line a b) :
    coord a b c q = coord a b c p ↔ q ∈ line a p := by
  have h₀ := mul_ne_zero (area_ne_iff.mpr hp) (area_ne_iff.mpr hq)
  have h₁ : area a c b ≠ 0 := by
    rw [area_swap, neg_ne_zero, ← area_cycle]
    exact area_ne_iff.mpr hc
  rw [← sub_eq_zero, ← mul_eq_zero_iff_right h₀, coord_diff hp hq, mul_eq_zero_iff_left h₁,
    area_cycle p a q, area_swap a q p, neg_eq_zero, area_eq_zero]

theorem grid_inj (hc : c ∉ line a b) (S : Finset Point) :
    Set.InjOn (grid a b c) ↑(off S a b) := by
  intro p hp q hq he
  have hp' := (mem_off.mp hp).2
  have hq' := (mem_off.mp hq).2
  have h₁ := (coord_eq_iff hc hp' hq').mp (congrArg Prod.fst he.symm)
  have h₂ := (coord_eq_iff (outside_swap hc) (outside_swap hp')
    (outside_swap hq')).mp (congrArg Prod.snd he.symm)
  rw [← area_eq_zero, area_cycle, area_eq_zero] at h₁ h₂
  by_contra hpq
  have hab : a ≠ b := fun h => hc (by simp [h, Collinear])
  have hx := line_unique (l := line p q) ⟨p,q,hpq,rfl⟩ h₁ h₂ hab
  exact hp' (hx ▸ left_mem_line p q)

theorem grid_area (hp : p ∉ line a b) (hq : q ∉ line a b) (hr : r ∉ line a b)
    (c : Point) :
    area (grid a b c p) (grid a b c q) (grid a b c r) *
      ((area p a b * area q a b) * (area p a b * area r a b)) =
      area a c b * area b c a * (area p a b * area p q r) := by
  have hq' := coord_diff (outside_swap hp) (outside_swap hq) c
  have hr' := coord_diff (outside_swap hp) (outside_swap hr) c
  rw [area_swap p b a, area_swap q b a, neg_mul_neg] at hq'
  rw [area_swap p b a, area_swap r b a, neg_mul_neg] at hr'
  rw [← pluecker p a b q r]
  change ((coord a b c q - coord a b c p) * (coord b a c r - coord b a c p) -
      (coord b a c q - coord b a c p) * (coord a b c r - coord a b c p)) * _ = _
  rw [sub_mul, mul_mul_mul_comm (_ - _) (_ - _) (_ * _) (_ * _), coord_diff hp hq, hr',
    mul_mul_mul_comm (_ - _) (_ - _) (_ * _) (_ * _), hq', coord_diff hp hr]
  ring

theorem grid_collinear_iff (hc : c ∉ line a b) (hp : p ∉ line a b)
    (hq : q ∉ line a b) (hr : r ∉ line a b) :
    Collinear (grid a b c p) (grid a b c q) (grid a b c r) ↔ Collinear p q r := by
  have h₁ : area a c b ≠ 0 := by
    rw [area_swap, neg_ne_zero, ← area_cycle]
    exact area_ne_iff.mpr hc
  have h₂ : area b c a ≠ 0 := by rw [area_cycle]; exact area_ne_iff.mpr hc
  have h₃ := mul_ne_zero (area_ne_iff.mpr hp) (area_ne_iff.mpr hq)
  have h₄ := mul_ne_zero (area_ne_iff.mpr hp) (area_ne_iff.mpr hr)
  rw [← mem_line, ← mem_line, ← area_eq_zero, ← area_eq_zero,
    ← mul_eq_zero_iff_right (mul_ne_zero h₃ h₄), grid_area hp hq hr,
    mul_eq_zero_iff_left (mul_ne_zero h₁ h₂), mul_eq_zero_iff_left (area_ne_iff.mpr hp)]

end Orchard.KM

#print axioms Orchard.KM.coord_eq_iff
#print axioms Orchard.KM.grid_inj
#print axioms Orchard.KM.grid_collinear_iff
