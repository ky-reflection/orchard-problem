import research.translation.RolleTower
import research.translation.ProjectionRigidity
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount
open RealRows.TheoremC.Spectrum RealRows.TheoremC.Spectrum.Elim ProjectiveCubic

open MvPolynomial
variable {ι : Type} {W : Family ι} {R : Fn ι → Prop}

def build (c : Box 4 → ℝ) : Bi :=
  ∑ j, C (c j) * (X false ^ j.1.val * X true ^ j.2.val)

theorem coef_build (c : Box 4 → ℝ) (i : Box 4) : (build c).coeff (idx i) = c i := by
  have d (j : Box 4) : Finsupp.single false j.1.val + Finsupp.single true j.2.val = idx j := by
    ext k; cases k <;> simp [idx]
  simp only [build,coeff_sum,X_pow_eq_monomial,monomial_mul_monomial,C_mul_monomial,mul_one,
    d,coeff_monomial,idx_inj.eq_iff]
  simp

theorem fit_build (c : Box 4 → ℝ) : Fits 4 (build c) := by
  intro k
  apply lt_of_le_of_lt (degreeOf_sum_le _ _ _)
  apply (Finset.sup_lt_iff (by decide : 0 < 4)).mpr
  intro j _
  apply lt_of_le_of_lt (degreeOf_C_mul_le _ _ _)
  apply lt_of_le_of_lt (degreeOf_mul_le _ _ _)
  apply lt_of_le_of_lt (Nat.add_le_add (degreeOf_pow_le _ _ _) (degreeOf_pow_le _ _ _))
  cases k <;> simp [degreeOf_X]

theorem reconstruct (A : Bi) (h : Fits 4 A) :
    build (fun j => A.coeff (idx j)) = A := by
  apply sub_eq_zero.mp
  apply fit_zero (n := 4)
  · exact fun i => lt_of_le_of_lt (degreeOf_sub_le _ _ _)
      (max_lt (fit_build _ _) (h i))
  intro i
  simp [coef_build]

def sample (c : Box 4 → ℝ) (x y : ℝ) :=
  ∑ j : Box 4, c j * (x^j.1.val * y^j.2.val)

theorem sample_eq (c : Box 4 → ℝ) (x y : ℝ) : eval (xy x y) (build c) = sample c x y := by
  simp [build,xy,sample]

theorem rescale (A : Bi) (d : Fits 4 A) (ne : A ≠ 0) {k : ℝ} (kn : k ≠ 0) :
    ∃ c : Box 4 → ℝ, build c ≠ 0 ∧
      ∀ x y, eval (xy (k*x) (k*y)) A = eval (xy x y) (build c) := by
  let c := fun j : Box 4 => A.coeff (idx j)*(k^j.1.val*k^j.2.val)
  refine ⟨c,?_,?_⟩
  · intro e
    apply ne
    apply fit_zero d
    intro j
    have z := coef_build c j
    rw [e] at z
    exact (mul_eq_zero.mp z.symm).resolve_right
      (mul_ne_zero (pow_ne_zero _ kn) (pow_ne_zero _ kn))
  intro x y
  conv_lhs => rw [← reconstruct A d]
  rw [sample_eq,sample_eq,sample,sample]
  apply sum_congr rfl
  intro j _
  unfold c
  rw [mul_pow,mul_pow]
  ring

namespace Family.Good
open Family
variable (h : W.Good R)
include h

theorem pow {f : Fn ι} (m : R f) (n : ℕ) : R (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact h.one
  | succ n ih => rw [pow_succ]; exact h.mul ih m

theorem self (x : Fn ι) : Adj R x x := by
  refine ⟨1,?_⟩
  simpa using h.mono h.one x 1

theorem samples {x y : Fn ι} (a : R x) (b : R y) (c : ι → Box 4 → ℝ) :
    R (fun i t => sample (c i) (x i t) (y i t)) := by
  let p := fun j : Box 4 => K (fun i => c i j)*(x^j.1.val*y^j.2.val)
  have sum (s : Finset (Box 4)) : R (∑ j ∈ s, p j) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact h.zero
    | @insert j s n ih =>
      rw [sum_insert n]
      exact h.add (h.mul (h.const _) (h.mul (h.pow a _) (h.pow b _))) ih
  convert sum Finset.univ using 1
  funext i t
  rw [Finset.sum_apply,Finset.sum_apply]
  rfl
end Family.Good

end Orchard.ZeroCount
