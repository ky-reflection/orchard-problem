import Orchard.Chart

/-!
# Invertible real projectivities in homogeneous coordinates

The three columns are arbitrary homogeneous coordinate triples.
Cramer's rule provides representatives of inverse images without division.
-/

noncomputable section
namespace Orchard.Nineteen
open Homogeneous

structure Frame where
  a : Homogeneous
  b : Homogeneous
  c : Homogeneous
  nonsingular : det a b c ≠ 0

namespace Frame
variable (M : Frame)

def act (p : Homogeneous) : Homogeneous :=
  ⟨M.a.x * p.x + M.b.x * p.y + M.c.x * p.z,
   M.a.y * p.x + M.b.y * p.y + M.c.y * p.z,
   M.a.z * p.x + M.b.z * p.y + M.c.z * p.z⟩

def back (p : Homogeneous) : Homogeneous :=
  ⟨det p M.b M.c, det M.a p M.c, det M.a M.b p⟩

theorem act_back (p : Homogeneous) : M.act (M.back p) = p.scale (det M.a M.b M.c) := by
  apply Homogeneous.ext <;> simp only [act, back, det, scale] <;> ring1

theorem back_act (p : Homogeneous) : M.back (M.act p) = p.scale (det M.a M.b M.c) := by
  apply Homogeneous.ext <;> simp only [act, back, det, scale] <;> ring1

set_option maxHeartbeats 2500000 in
theorem det_act (p q r : Homogeneous) :
    det (M.act p) (M.act q) (M.act r) = det M.a M.b M.c * det p q r := by
  simp only [det, act]
  ring1

theorem valid_act {p : Homogeneous} (hp : p.Valid) : (M.act p).Valid := by
  unfold Valid
  by_contra! h
  have he := M.back_act p
  simp only [back, scale, det, h.1, h.2.1, h.2.2, mul_zero, zero_mul, zero_add, sub_zero,
    Homogeneous.mk.injEq] at he
  rcases hp with hx | hy | hz
  · exact (mul_ne_zero M.nonsingular hx) he.1.symm
  · exact (mul_ne_zero M.nonsingular hy) he.2.1.symm
  · exact (mul_ne_zero M.nonsingular hz) he.2.2.symm

theorem valid_back {p : Homogeneous} (hp : p.Valid) : (M.back p).Valid := by
  unfold Valid
  by_contra! h
  have he := M.act_back p
  simp only [act, scale, h.1, h.2.1, h.2.2, mul_zero, zero_add, Homogeneous.mk.injEq] at he
  rcases hp with hx | hy | hz
  · exact (mul_ne_zero M.nonsingular hx) he.1.symm
  · exact (mul_ne_zero M.nonsingular hy) he.2.1.symm
  · exact (mul_ne_zero M.nonsingular hz) he.2.2.symm

theorem det_back (p q r : Homogeneous) :
    det p q (M.back r) = det (M.act p) (M.act q) r := by
  apply mul_left_cancel₀ M.nonsingular
  rw [← M.det_act, M.act_back]
  simp only [scale, det]
  ring1

/-- A representative of a point after reversing the chosen shear. -/
def unshear (p : Point) (u v : ℝ) : Homogeneous := ⟨p.1, p.2, 1 - u*p.1 - v*p.2⟩

theorem den_unshear (p : Point) (u v : ℝ) : (unshear p u v).den u v = 1 := by
  simp only [unshear, den]
  ring1

theorem valid_unshear (p : Point) (u v : ℝ) : (unshear p u v).Valid := by
  unfold Valid
  by_contra! h
  have he := den_unshear p u v
  simp [den, h.1, h.2.1, h.2.2] at he

theorem affine_unshear (p : Point) (u v : ℝ) : (unshear p u v).affine u v = p := by
  simp [affine, den_unshear]
  rfl

end Frame
end Orchard.Nineteen

#print axioms Orchard.Nineteen.Frame.det_act
#print axioms Orchard.Nineteen.Frame.det_back
#print axioms Orchard.Nineteen.Frame.valid_act
#print axioms Orchard.Nineteen.Frame.valid_back
