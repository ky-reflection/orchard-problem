import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

namespace OrchardAudit86

/-- In lattice coordinates the third point C excludes the reversed sign. -/
theorem reflected_sign (x y d : ℤ) :
    (x-d)-(y-d)=x-y ∧ -((x-d)+y) = -(x+(y-d)) := by omega

def inside (R x y z : ℤ) : Prop :=
  x+y+z=0 ∧ -R ≤ x ∧ x ≤ R ∧ -R ≤ y ∧ y ≤ R ∧ -R ≤ z ∧ z ≤ R

theorem inner_box (R e x y z d : ℤ) (h : inside (R-e) x y z)
    (hd : 0 ≤ d) (he : 2*d ≤ e) :
    inside R (x-d) y (z+d) ∧ inside R x (y-d) (z+d) ∧
      inside R (x-d) (y-d) (z+2*d) := by
  unfold inside at *
  omega

theorem outer_box (R x y z d : ℤ) (h : inside R x y z)
    (hz : z ≤ 0) (hx : x ≤ -z) (hy : y ≤ -z)
    (hd : 0 ≤ d) (hi : 3*d ≤ R) :
    inside R (x-d) y (z+d) ∧ inside R x (y-d) (z+d) ∧
      inside R (x-d) (y-d) (z+2*d) := by
  unfold inside at *
  omega

/-- The numerical budget uses only R >= 10^6 in this step. -/
theorem shell_budget (R : ℚ) (hr : 10^6 ≤ R) :
    let e : ℚ := 1/10^20
    let η : ℚ := 1/10^6
    15 * (60*e*R/η)^2 + 12*3*80*e*R*(η*R+1) + 18*(e/200)*R^2
      < e*R^2/2 := by
  dsimp
  have hp : 0 < R := by linarith
  have h := mul_le_mul_of_nonneg_right hr hp.le
  norm_num at h ⊢
  nlinarith only [h,hp]

noncomputable def hom (a b c d t : ℝ) := (a*t+b)/(c*t+d)

theorem hom_diff (a b c d x y : ℝ) (hx : c*x+d ≠ 0) (hy : c*y+d ≠ 0) :
    (hom a b c d x - hom a b c d y) * ((c*x+d)*(c*y+d)) =
    (a*d-b*c)*(x-y) := by
  unfold hom
  rw [div_sub_div _ _ hx hy, div_mul_cancel₀ _ (mul_ne_zero hx hy)]
  ring

theorem step_distance (a b c d x y H : ℝ) (hx : c*x+d ≠ 0) (hy : c*y+d ≠ 0)
    (h : 0 < H) (h1 : |c*x+d| ≤ H) (h2 : |c*y+d| ≤ H)
    (hxy : 1 ≤ |x-y|) :
    |a*d-b*c| / H^2 ≤ |hom a b c d x - hom a b c d y| := by
  apply (div_le_iff₀ (by positivity : 0 < H^2)).mpr
  calc
    _ ≤ |a*d-b*c| * |x-y| := le_mul_of_one_le_right (abs_nonneg _) hxy
    _ = |hom a b c d x - hom a b c d y| * (|c*x+d| * |c*y+d|) := by
      simpa only [abs_mul] using (congrArg (fun z : ℝ => |z|) (hom_diff a b c d x y hx hy)).symm
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) h.le) (abs_nonneg _)

/-- A matrix orthogonal to all trace-zero matrices is scalar.
    This is the precise nonzero-test for the trace hyperplane. -/
theorem trace_test (u v w z : ℝ)
    (vanish : ∀ a b c : ℝ, b*u-a*w+c*v-b*z = 0) :
    w=0 ∧ v=0 ∧ u=z := by
  have h1 := vanish 1 0 0
  have h2 := vanish 0 0 1
  have h3 := vanish 0 1 0
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Ordered collinear triples in the cubic group give translations, including repeats. -/
theorem reflection_translation {G : Type*} [AddCommGroup G] (κ x y t : G) :
    κ - (x + (κ - (y+t))) = t + (y-x) := by abel

#print axioms reflected_sign
#print axioms inner_box
#print axioms outer_box
#print axioms shell_budget
#print axioms hom_diff
#print axioms step_distance
#print axioms trace_test
#print axioms reflection_translation
end OrchardAudit86
