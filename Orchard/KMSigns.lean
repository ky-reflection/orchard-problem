import Orchard.KMRadial

/-!
# The sign obstruction on an exposed line

For three originals a,b,c on a line exposed at p, multiply the six
ordered signs in the proof below. Reversing each of the three unordered
pairs gives minus a square. A repeated direction at a, however, forces
the two factors with second argument a to have the same sign. This is
also true if all normalized lines evaluate on one side of 1 at a.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.KM

def side (p v a b : Point) : ℝ := wedge (vec p a) v * area p a b

def OneSide (S : Finset Point) (p a : Point) : Prop :=
  (∀ e ∈ dual S p, dot e (vec p a) ≤ 1) ∨ (∀ e ∈ dual S p, 1 ≤ dot e (vec p a))

variable {S : Finset Point} {p a b c d e v : Point}

theorem sign_transfer (hs : Supports (dual S p) d v)
    (he : e ∈ dual S p) (hne : e ≠ d) (ha : a ∈ plane p d) (ha' : a ∈ plane p e)
    (h : area p a b ≠ 0) :
    0 < (dot d (vec p b) - dot e (vec p b)) * side p v a b := by
  unfold side
  rw [← mul_assoc, transfer ha ha']
  change 0 < (dot d v - dot e v) * area p a b * area p a b
  rw [mul_assoc, ← sq]
  exact mul_pos (sub_pos.mpr (hs e he hne)) (sq_pos_of_ne_zero h)

private theorem cancel_sign {x y a b : ℝ} (hx : 0 < x*a) (hy : 0 < y*b)
    (h : 0 ≤ x*y) : 0 < a*b := by
  apply pos_of_mul_pos_right _ h
  rw [mul_mul_mul_comm]
  exact mul_pos hx hy

theorem same_sign_repeated (hs : Supports (dual S p) d v)
    (ha : a ∈ pointsOn S (plane p d)) (hb : b ∈ pointsOn S (plane p d))
    (hc : c ∈ plane p d) (hac : a ≠ c) (hbc : b ≠ c) (hr : Repeated S p c) :
    0 < side p v a c * side p v b c := by
  obtain ⟨has, ha⟩ := mem_pointsOn.mp ha
  obtain ⟨hbs, hb⟩ := mem_pointsOn.mp hb
  obtain ⟨r, hr, hrp, hrc, hl⟩ := hr
  obtain ⟨e, he, hed, hae, hre, _⟩ := replacement hc ha hac.symm has hr hrp hrc hl
  obtain ⟨f, hf, hfd, hbf, hrf, _⟩ := replacement hc hb hbc.symm hbs hr hrp hrc hl
  have h₁ := sign_transfer hs he hed ha hae (area_ne ha hc hac)
  have h₂ := sign_transfer hs hf hfd hb hbf (area_ne hb hc hbc)
  rw [radial_value hre hrf hl] at h₁
  exact cancel_sign h₁ h₂ (mul_self_nonneg _)

theorem same_sign_one_side (hs : Supports (dual S p) d v)
    (ha : a ∈ pointsOn S (plane p d)) (hb : b ∈ pointsOn S (plane p d))
    (hc : c ∈ plane p d) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha' : Repeated S p a) (hb' : Repeated S p b) (hr : OneSide S p c) :
    0 < side p v a c * side p v b c := by
  obtain ⟨has, ha⟩ := mem_pointsOn.mp ha
  obtain ⟨hbs, hb⟩ := mem_pointsOn.mp hb
  obtain ⟨e, he, hed, hae, _⟩ := another hb ha hab.symm has hb'
  obtain ⟨f, hf, hfd, hbf, _⟩ := another ha hb hab hbs ha'
  have h₁ := sign_transfer hs he hed ha hae (area_ne ha hc hac)
  have h₂ := sign_transfer hs hf hfd hb hbf (area_ne hb hc hbc)
  apply cancel_sign h₁ h₂
  rw [mem_plane.mp hc]
  rcases hr with h | h
  · exact mul_nonneg (sub_nonneg.mpr (h e he)) (sub_nonneg.mpr (h f hf))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h e he)) (sub_nonpos.mpr (h f hf))

theorem sign_cycle (p v a b c : Point) :
    side p v a c * side p v b c *
      (side p v b a * side p v c a) * (side p v c b * side p v a b) ≤ 0 := by
  have hs := sq_nonneg (wedge (vec p a) v * wedge (vec p b) v * wedge (vec p c) v *
    area p a b * area p b c * area p c a)
  unfold side
  rw [area_swap p a c, area_swap p b a, area_swap p c b]
  linear_combination hs

theorem no_three (hs : Supports (dual S p) d v)
    (ha : a ∈ pointsOn S (plane p d)) (hb : b ∈ pointsOn S (plane p d))
    (hc : c ∈ pointsOn S (plane p d)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha' : Repeated S p a) (hb' : Repeated S p b)
    (hc' : Repeated S p c ∨ OneSide S p c) : False := by
  have h₁ := same_sign_repeated hs hb hc (mem_pointsOn.mp ha).2 hab.symm hac.symm ha'
  have h₂ := same_sign_repeated hs hc ha (mem_pointsOn.mp hb).2 hbc.symm hab hb'
  have h₃ : 0 < side p v a c * side p v b c := by
    rcases hc' with h | h
    · exact same_sign_repeated hs ha hb (mem_pointsOn.mp hc).2 hac hbc h
    · exact same_sign_one_side hs ha hb (mem_pointsOn.mp hc).2 hab hac hbc ha' hb' h
  exact (sign_cycle p v a b c).not_gt (mul_pos (mul_pos h₃ h₁) h₂)

end Orchard.KM

#print axioms Orchard.KM.same_sign_repeated
#print axioms Orchard.KM.same_sign_one_side
#print axioms Orchard.KM.sign_cycle
