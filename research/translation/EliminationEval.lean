import research.translation.EliminationBox
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Spectrum.Elim

open Polynomial

def enc {L : Type*} [Field L] (f : Fin 129 → L) : L[X] :=
  ∑ i, C (f i)*X^i.val

theorem enc_eval {L : Type*} [Field L] (f : Fin 129 → L) (u : L) :
    (enc f).eval u = ∑ i, f i * u ^ i.val := by
  simp [enc,eval_finsetSum]

theorem enc_coeff {L : Type*} [Field L] (f : Fin 129 → L) (i : Fin 129) :
    (enc f).coeff i.val = f i := by
  rw [enc,← lcoeff_apply,map_sum]
  simp only [lcoeff_apply,coeff_C_mul_X_pow,Fin.val_inj]
  simp

theorem enc_degree {L : Type*} [Field L] (f : Fin 129 → L) : (enc f).natDegree ≤ 128 := by
  by_contra! h
  have z : enc f ≠ 0 := fun e => by rw [e,natDegree_zero] at h; omega
  apply leadingCoeff_ne_zero.mpr z
  rw [← coeff_natDegree]
  generalize e : (enc f).natDegree = n at h ⊢
  rw [enc,← lcoeff_apply,map_sum]
  apply sum_eq_zero
  intro i _
  rw [lcoeff_apply,coeff_C_mul_X_pow,ite_eq_right (by omega)]

def row (c : Small → ℝ) (i : Fin 129) := enc fun j => c (i,j)

def test (c : Small → ℝ) (u z : ℝ) := ∑ i : Fin 129, (row c i).eval z * u ^ i.val

theorem test_eq (c : Small → ℝ) (u z : ℝ) :
    test c u z = ∑ i : Small, c i*u^i.1.val*z^i.2.val := by
  rw [test,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [row,enc_eval,sum_mul]
  exact sum_congr rfl fun j _ => by ring

open MvPolynomial in
theorem consequence {A H D : Bi} (ha : Fits 4 A) (ne : A ≠ 0) (hh : Fits 19 H)
    (hd : Fits 19 D) :
    ∃ c : Small → ℝ, (∃ i, c i ≠ 0) ∧ ∀ (w : Bool → ℝ) (z : ℝ),
      MvPolynomial.eval w A = 0 → MvPolynomial.eval w D ≠ 0 →
      MvPolynomial.eval w H = z * MvPolynomial.eval w D → test c (w false) z = 0 := by
  obtain ⟨c,Q,n,e⟩ := eliminate ha ne hh hd
  refine ⟨c,n,?_⟩
  intro w z v d r
  have b := congrArg (MvPolynomial.eval w) e
  rw [map_add,map_mul,v,zero_mul,add_zero,map_zero,map_sum] at b
  apply mul_right_cancel₀ (pow_ne_zero 128 d)
  rw [test_eq,sum_mul,zero_mul,← b]
  apply sum_congr rfl
  intro i _
  rw [map_mul,MvPolynomial.eval_C,vec,map_mul,map_mul,map_pow,map_pow,map_pow,
    MvPolynomial.eval_X,r,mul_pow]
  have h : (MvPolynomial.eval w D)^i.2.val * (MvPolynomial.eval w D)^(128-i.2.val) =
      (MvPolynomial.eval w D)^128 := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [← h]; ring

end Orchard.RealRows.TheoremC.Spectrum.Elim
