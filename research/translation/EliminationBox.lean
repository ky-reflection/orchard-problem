import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith

noncomputable section
open scoped Classical
open MvPolynomial Finset
namespace Orchard.RealRows.TheoremC.Spectrum.Elim
abbrev Bi := MvPolynomial Bool ℝ
abbrev Box (n : ℕ) := Fin n × Fin n
abbrev Small := Box 129
variable {n : ℕ}

def idx (x : Box n) : Bool →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun b => if b then x.2.val else x.1.val

theorem idx_inj : Function.Injective (@idx n) := by
  intro a b e
  exact Prod.ext (Fin.ext (congrArg (fun f : Bool →₀ ℕ => f false) e))
    (Fin.ext (congrArg (fun f : Bool →₀ ℕ => f true) e))

def Fits (n : ℕ) (A : Bi) := ∀ i, A.degreeOf i < n

theorem fit_zero {A : Bi} (h : Fits n A) (e : ∀ i : Box n, A.coeff (idx i) = 0) :
    A = 0 := by
  ext d
  change A.coeff d = 0
  by_contra ne
  have lt (i : Bool) := (le_degreeOf_of_mem_support i (mem_support_iff.mpr ne)).trans_lt (h i)
  let j : Box n := (⟨d false,lt false⟩,⟨d true,lt true⟩)
  have z : idx j = d := by ext i; cases i <;> rfl
  exact ne (z ▸ e j)

theorem depend {ι : Type*} [Fintype ι] (p : ι → Bi) (big : n*n < Fintype.card ι)
    (fit : ∀ i, Fits n (p i)) :
    ∃ w : ι → ℝ, (∑ i, C (w i)*p i) = 0 ∧ ∃ i, w i ≠ 0 := by
  let v : ι → Box n → ℝ := fun i j => (p i).coeff (idx j)
  have neg : ¬ LinearIndependent ℝ v := by
    intro hi
    have e := hi.fintype_card_le_finrank
    simp [Box] at e
    omega
  obtain ⟨w,h,k⟩ := Fintype.not_linearIndependent_iff.mp neg
  refine ⟨w,fit_zero (n := n) ?_ ?_,k⟩
  · intro b
    apply lt_of_le_of_lt (degreeOf_sum_le _ _ _)
    apply Finset.sup_lt_iff (by have := fit k.choose b; omega : 0 < n) |>.mpr
    exact fun i _ => (degreeOf_C_mul_le _ _ _).trans_lt (fit i b)
  intro j
  have e := congrFun h j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v] at e
  rw [coeff_sum]; simp only [coeff_C_mul]; exact e

def vec (d : Small) (H D : Bi) : Bi :=
  (X false)^d.1.val * H^d.2.val * D^(128-d.2.val)

theorem vec_fit (s : Small) {H D : Bi} (h : Fits 19 H) (d : Fits 19 D) :
    Fits 2433 (vec s H D) := by
  intro i
  apply lt_of_le_of_lt (degreeOf_mul_le _ _ _)
  have v := (degreeOf_mul_le i ((X false : Bi)^s.1.val) (H^s.2.val)).trans
    (Nat.add_le_add (degreeOf_pow_le _ _ _) ((degreeOf_pow_le _ _ _).trans
      (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (h i)))))
  have w := (degreeOf_pow_le i D (128-s.2.val)).trans (Nat.mul_le_mul_left _
    (Nat.le_of_lt_succ (d i)))
  rw [degreeOf_X] at v
  split at v <;> simp only [mul_one,mul_zero] at v <;> omega

private theorem aux {m : ℕ} (big : 2433*2433 < Fintype.card (Small ⊕ Box m)) (hm : m ≤ 2430) {A H D : Bi} (ha : Fits 4 A) (ne : A ≠ 0) (hh : Fits 19 H)
    (hd : Fits 19 D) :
    ∃ (c : Small → ℝ) (Q : Bi), (∃ i, c i ≠ 0) ∧
      (∑ i, C (c i)*vec i H D) + A*Q = 0 := by
  let T : Small ⊕ Box m → Bi :=
    Sum.elim (fun s => vec s H D) (fun d => A * monomial (idx d) 1)
  have fit (i) : Fits 2433 (T i) := by
    cases i with
    | inl i => exact vec_fit _ hh hd
    | inr j =>
      intro b
      change (A * monomial (idx j) 1).degreeOf b < _
      apply lt_of_le_of_lt (degreeOf_mul_le _ _ _)
      rw [degreeOf_monomial_eq _ _ (by norm_num : (1:ℝ) ≠ 0)]
      have u : idx j b < m := by cases b; exact j.1.isLt; exact j.2.isLt
      have := ha b
      omega
  obtain ⟨c,e,k⟩ := depend T big fit
  let Q : Bi := ∑ j : Box m, C (c (.inr j))*monomial (idx j) 1
  rw [Fintype.sum_sum_type] at e
  have eq : (∑ i : Small, C (c (.inl i))*vec i H D) + A*Q = 0 := by
    unfold Q
    rw [mul_sum]
    simp only [T,Sum.elim_inl,Sum.elim_inr] at e
    simpa only [mul_left_comm A] using e
  refine ⟨fun i => c (.inl i),Q,?_,eq⟩
  by_contra! zero
  simp only [zero,map_zero,zero_mul,sum_const_zero,zero_add] at eq
  have q := (mul_eq_zero.mp eq).resolve_left ne
  obtain ⟨i,hi⟩ := k
  cases i with
  | inl i => exact hi (zero i)
  | inr j =>
    have b := congrArg (fun f : Bi => f.coeff (idx j)) q
    simp only [Q,coeff_sum,coeff_C_mul,coeff_monomial,idx_inj.eq_iff,AddMonoidAlgebra.coeff_zero] at b
    simp at b
    exact hi b

theorem eliminate {A H D : Bi} (ha : Fits 4 A) (ne : A ≠ 0) (hh : Fits 19 H)
    (hd : Fits 19 D) :
    ∃ (c : Small → ℝ) (Q : Bi), (∃ i, c i ≠ 0) ∧
      (∑ i, C (c i)*vec i H D) + A*Q = 0 := by
  apply aux (m := 2430) _ le_rfl ha ne hh hd
  simp only [Small,Box,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  decide

end Orchard.RealRows.TheoremC.Spectrum.Elim
