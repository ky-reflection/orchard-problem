import Orchard.Chart
import triples.orchard_determinant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic

/-!
# A real cyclic configuration

The projective representatives are [sin θ : cos θ : sin³ θ] for
θ = iπ/n. All points are put in a single affine chart after the
determinant and separation tests, so no angle is discarded.
-/

noncomputable section
namespace Orchard
namespace CyclicCurve

open Real

def curve (t : ℝ) : Homogeneous := ⟨sin t, cos t, sin t ^ 3⟩

theorem valid (t : ℝ) : (curve t).Valid := by
  by_cases hs : sin t = 0
  · right
    left
    intro hc
    change cos t = 0 at hc
    have h := cos_sq_add_sin_sq t
    simp [hc, hs] at h
  · exact Or.inl hs

theorem determinant (a b c : ℝ) :
    Homogeneous.det (curve a) (curve b) (curve c) =
      sin (a-b) * sin (a-c) * sin (b-c) * sin (a+b+c) := by
  have diff (s t : ℝ) : sin s * cos t - sin t * cos s = sin (s-t) := by
    rw [sin_sub, mul_comm (cos s)]
  simp only [Homogeneous.det, curve]
  rw [OrchardRange.cubic_determinant (sin a) (sin b) (sin c) (cos a) (cos b) (cos c)
    (cos_sq_add_sin_sq a) (cos_sq_add_sin_sq b) (cos_sq_add_sin_sq c)]
  rw [diff, diff, diff]
  congr 1
  rw [sin_add, sin_add, cos_add]
  ring1

/-- An integer lift handles signed differences as well as triple sums. -/
theorem sin_index_zero (n : ℕ) [NeZero n] (a : ℤ) :
    sin ((a : ℝ) * π / (n : ℝ)) = 0 ↔ (a : ZMod n) = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [sin_eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    rw [eq_div_iff hn] at hk
    refine ⟨k, ?_⟩
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_mul, Int.cast_natCast]
    apply mul_right_cancel₀ Real.pi_ne_zero
    rw [← hk]
    ring1
  · rintro ⟨k, rfl⟩
    refine ⟨k, (eq_div_iff hn).mpr ?_⟩
    rw [Int.cast_mul, Int.cast_natCast]
    ring1

variable {n : ℕ} [NeZero n]

def angle (i : ZMod n) := (i.val : ℝ) * π / (n : ℝ)

theorem sin_sub_angle (i j : ZMod n) :
    sin (angle i - angle j) = 0 ↔ i = j := by
  simpa only [angle, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val,
    sub_mul, sub_div, sub_eq_zero] using sin_index_zero n ((i.val : ℤ) - j.val)

theorem sin_add_angle (i j k : ZMod n) :
    sin (angle i + angle j + angle k) = 0 ↔ i + j + k = 0 := by
  simpa only [angle, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val,
    add_mul, add_div] using sin_index_zero n ((i.val : ℤ) + j.val + k.val)

theorem separate (i j : ZMod n) (h : i ≠ j) :
    ¬ Homogeneous.Proportional (curve (angle i)) (curve (angle j)) := by
  rintro ⟨a, _, he⟩
  have hx := congrArg Homogeneous.x he
  have hy := congrArg Homogeneous.y he
  change sin (angle i) = a * sin (angle j) at hx
  change cos (angle i) = a * cos (angle j) at hy
  apply h
  rw [← sin_sub_angle, sin_sub, hx, hy]
  ring1

theorem det_zero (i j k : ZMod n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Homogeneous.det (curve (angle i)) (curve (angle j)) (curve (angle k)) = 0 ↔
      i + j + k = 0 := by
  rw [determinant]
  simp only [mul_eq_zero, sin_sub_angle, sin_add_angle, hij, hik, hjk, false_or]

end CyclicCurve

/-- Every positive size has a real affine model in which three distinct
    indices are collinear precisely when their sum is zero modulo n. -/
theorem cyclicPoints (n : ℕ) [NeZero n] :
    ∃ f : ZMod n → Point, Function.Injective f ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        (Collinear (f i) (f j) (f k) ↔ i + j + k = 0) := by
  obtain ⟨f, hinj, h⟩ := Homogeneous.exists_affine
    (fun i : ZMod n => CyclicCurve.curve (CyclicCurve.angle i))
    (fun _ => CyclicCurve.valid _) CyclicCurve.separate
  refine ⟨f, hinj, ?_⟩
  intro i j k hij hik hjk
  exact (h i j k).trans (CyclicCurve.det_zero i j k hij hik hjk)

end Orchard

#print axioms Orchard.CyclicCurve.determinant
#print axioms Orchard.CyclicCurve.sin_index_zero
#print axioms Orchard.CyclicCurve.separate
#print axioms Orchard.CyclicCurve.det_zero
#print axioms Orchard.cyclicPoints
