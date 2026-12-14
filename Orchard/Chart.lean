import Orchard.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Ring.Basic

/-!
# A common affine chart for a finite family of homogeneous points

Choose the line at infinity with equation uX + vY + Z = 0.
First avoid the exceptional values of v on X = 0, then those of u
on the remaining points. The coordinate change has determinant one.
-/

noncomputable section
namespace Orchard

/-- A coordinate representative. The zero vector is excluded by Valid. -/
structure Homogeneous where
  x : ℝ
  y : ℝ
  z : ℝ

namespace Homogeneous

def Valid (p : Homogeneous) : Prop := p.x ≠ 0 ∨ p.y ≠ 0 ∨ p.z ≠ 0

def scale (p : Homogeneous) (c : ℝ) : Homogeneous := ⟨c*p.x, c*p.y, c*p.z⟩

def Proportional (p q : Homogeneous) : Prop := ∃ c : ℝ, c ≠ 0 ∧ p = q.scale c

def det (p q r : Homogeneous) : ℝ :=
  p.x*q.y*r.z + q.x*r.y*p.z + r.x*p.y*q.z -
  q.x*p.y*r.z - r.x*q.y*p.z - p.x*r.y*q.z

def den (p : Homogeneous) (u v : ℝ) := u*p.x + (v*p.y + p.z)

def shear (p : Homogeneous) (u v : ℝ) : Homogeneous := ⟨p.x, p.y, p.den u v⟩

def affine (p : Homogeneous) (u v : ℝ) : Point := (p.x / p.den u v, p.y / p.den u v)

def lift (p : Point) : Homogeneous := ⟨p.1, p.2, 1⟩

variable {p q r : Homogeneous} {u v : ℝ}

theorem ext (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p
  cases q
  simp_all

theorem den_scale (p : Homogeneous) (a u v : ℝ) :
    (p.scale a).den u v = a*p.den u v := by
  simp only [den, scale]
  ring1

theorem scale_scale (p : Homogeneous) (a b : ℝ) :
    (p.scale a).scale b = p.scale (b*a) := by
  simp only [scale, mul_assoc]

theorem shear_scale (p : Homogeneous) (a u v : ℝ) :
    (p.scale a).shear u v = (p.shear u v).scale a := by
  rw [shear, den_scale]
  rfl

theorem shear_injective (u v : ℝ) : Function.Injective (fun p : Homogeneous => p.shear u v) := by
  intro p q he
  have hx := congrArg Homogeneous.x he
  have hy := congrArg Homogeneous.y he
  change p.x = q.x at hx
  change p.y = q.y at hy
  have hz : p.den u v = q.den u v := congrArg Homogeneous.z he
  rw [den, den, hx, hy] at hz
  exact ext hx hy (add_left_cancel (add_left_cancel hz))

theorem scale_lift_affine (hp : p.den u v ≠ 0) :
    (lift (p.affine u v)).scale (p.den u v) = p.shear u v := by
  simp only [affine, lift, scale, shear, mul_div_cancel₀ _ hp, mul_one]

/-- On the chart, equality of points is exactly nonzero scalar equivalence. -/
theorem affine_eq_iff (hp : p.den u v ≠ 0) (hq : q.den u v ≠ 0) :
    p.affine u v = q.affine u v ↔ Proportional p q := by
  constructor
  · intro h
    refine ⟨p.den u v / q.den u v, div_ne_zero hp hq, shear_injective u v ?_⟩
    change p.shear u v = (q.scale _).shear u v
    rw [shear_scale, ← scale_lift_affine hp, ← scale_lift_affine hq, h,
      scale_scale, div_mul_cancel₀ _ hq]
  · rintro ⟨a, ha, rfl⟩
    rw [affine, affine, den_scale]
    simp only [scale, mul_div_mul_left _ _ ha]

theorem det_scale (p q r : Homogeneous) (a b c : ℝ) :
    det (p.scale a) (q.scale b) (r.scale c) = a*b*c*det p q r := by
  simp only [det, scale]
  ring1

theorem det_shear (p q r : Homogeneous) (u v : ℝ) :
    det (p.shear u v) (q.shear u v) (r.shear u v) = det p q r := by
  simp only [det, shear, den]
  ring1

theorem det_lift (p q r : Point) :
    det (lift p) (lift q) (lift r) =
      (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) := by
  simp only [det, lift]
  ring1

/-- All three denominators are required, including for collinear triples. -/
theorem collinear_affine_iff (hp : p.den u v ≠ 0) (hq : q.den u v ≠ 0)
    (hr : r.den u v ≠ 0) :
    Collinear (p.affine u v) (q.affine u v) (r.affine u v) ↔ det p q r = 0 := by
  have h := det_scale (lift (p.affine u v)) (lift (q.affine u v)) (lift (r.affine u v))
    (p.den u v) (q.den u v) (r.den u v)
  rw [scale_lift_affine hp, scale_lift_affine hq, scale_lift_affine hr, det_shear, det_lift] at h
  rw [h]
  simp only [mul_eq_zero, hp, hq, hr, false_or, sub_eq_zero, Collinear]

variable {ι : Type*} [Finite ι]

/-- A line avoiding all the representatives, including any originally at infinity. -/
theorem exists_chart (f : ι → Homogeneous) (hf : ∀ i, (f i).Valid) :
    ∃ u v : ℝ, ∀ i, (f i).den u v ≠ 0 := by
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  obtain ⟨v, hv⟩ := (Set.finite_range fun i => -(f i).z / (f i).y).exists_notMem
  obtain ⟨u, hu⟩ := (Set.finite_range fun i => -(v*(f i).y + (f i).z) / (f i).x).exists_notMem
  refine ⟨u, v, ?_⟩
  intro i h
  unfold den at h
  by_cases hx : (f i).x = 0
  · rw [hx, mul_zero, zero_add] at h
    by_cases hy : (f i).y = 0
    · rw [hy, mul_zero, zero_add] at h
      exact (((hf i).resolve_left (not_not.mpr hx)).resolve_left (not_not.mpr hy)) h
    exact hv ⟨i, (div_eq_iff hy).mpr (add_eq_zero_iff_eq_neg.mp h).symm⟩
  exact hu ⟨i, (div_eq_iff hx).mpr (add_eq_zero_iff_eq_neg.mp h).symm⟩

theorem exists_affine (f : ι → Homogeneous) (hf : ∀ i, (f i).Valid)
    (sep : ∀ i j, i ≠ j → ¬ Proportional (f i) (f j)) :
    ∃ g : ι → Point, Function.Injective g ∧
      ∀ i j k, Collinear (g i) (g j) (g k) ↔ det (f i) (f j) (f k) = 0 := by
  obtain ⟨u, v, h⟩ := exists_chart f hf
  refine ⟨fun i => (f i).affine u v, ?_, fun i j k => collinear_affine_iff (h i) (h j) (h k)⟩
  intro i j he
  by_contra hij
  exact sep i j hij ((affine_eq_iff (h i) (h j)).mp he)

end Homogeneous
end Orchard

#print axioms Orchard.Homogeneous.affine_eq_iff
#print axioms Orchard.Homogeneous.collinear_affine_iff
#print axioms Orchard.Homogeneous.exists_chart
#print axioms Orchard.Homogeneous.exists_affine
