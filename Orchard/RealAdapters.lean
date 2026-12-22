import Orchard.Basic
import triples.orchard_determinant
import triples.orchard_plane_matrix
import triples.orchard_components

/-!
# Using the Std algebra and arithmetic with Mathlib real numbers

The affine conclusions apply to actual lists of real pairs. The assumptions
on the equations and their marking are explicit in `OrchardPlane.Rows`.
-/

namespace Orchard

theorem real_cubic_determinant (a b c x y z : ℝ)
    (ha : x^2 + a^2 = 1) (hb : y^2 + b^2 = 1) (hc : z^2 + c^2 = 1) :
    a*y*c^3 + b*z*a^3 + c*x*b^3 - b*x*c^3 - c*y*a^3 - a*z*b^3 =
      (a*y-b*x)*(a*z-c*x)*(b*z-c*y)*(a*y*z+b*x*z+c*x*y-a*b*c) :=
  OrchardRange.cubic_determinant a b c x y z ha hb hc

variable {α : Type} {C : List α} {P : List Point}
  {a : α → ℤ} {m : α → Point → ℤ} {F : α → OrchardPlane.Form ℝ}

theorem real_matrix (rows : OrchardPlane.Rows C P a m F id) :
    OrchardIncidence.Matrix C P a m :=
  rows.ordered_matrix

theorem real_certificate (rows : OrchardPlane.Rows C P a m F id)
    (ha : ∀ i ∈ C, 9 < a i) {n : ℤ} (hn : (P.length : ℤ) ≤ n) :
    ∃ (w : α → ℤ) (c T : ℤ), OrchardIncidence.Certificate C a w n c T :=
  rows.ordered_certificate ha hn

theorem int_formula (n : ℕ) :
    (formula n : ℤ) = (n : ℤ) * ((n : ℤ) - 3) / 6 + 1 := by
  unfold formula
  apply Int.toNat_of_nonneg
  by_cases hn : 3 ≤ n
  · have he := Int.mul_nonneg (show (0 : ℤ) ≤ n by omega)
      (show (0 : ℤ) ≤ (n : ℤ) - 3 by omega)
    omega
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h with h | h | h <;> subst n <;> decide

theorem six_formula (n : ℕ) :
    6 * (formula n : ℤ) = (n : ℤ) * n - 3 * n +
      2 * (if (n : ℤ) % 3 = 0 then 3 else 1) := by
  rw [int_formula]
  exact OrchardRange.cyclic_count n

end Orchard

#print axioms Orchard.real_cubic_determinant
#print axioms Orchard.real_matrix
#print axioms Orchard.real_certificate
#print axioms Orchard.int_formula
#print axioms Orchard.six_formula
