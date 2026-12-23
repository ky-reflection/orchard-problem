import research.translation.EliminationEval
import Orchard.PencilRatio
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Spectrum.Elim

open MvPolynomial Filter Topology

def xy (t y : ℝ) (i : Bool) := if i then y else t

def rank (A : Bi) := A.degreeOf false + A.degreeOf true

theorem drop {A : Bi} (fit : Fits 4 A) {i : Bool} (n : pderiv i A ≠ 0) :
    Fits 4 (pderiv i A) ∧ rank (pderiv i A) < rank A := by
  have h (d : Bool →₀ ℕ) (hd : d ∈ (pderiv i A).support) (k : Bool) :
      d k + (Finsupp.single i 1 : Bool →₀ ℕ) k ≤ A.degreeOf k := by
    rw [mem_support_iff,coeff_pderiv] at hd
    exact le_degreeOf_of_mem_support k (mem_support_iff.mpr (left_ne_zero_of_mul hd))
  have le (k : Bool) : (pderiv i A).degreeOf k ≤ A.degreeOf k :=
    degreeOf_le_iff.mpr fun d hd => (Nat.le_add_right _ _).trans (h d hd k)
  have pos : 0 < A.degreeOf i := by
    obtain ⟨d,hd⟩ := support_nonempty.mpr n
    have := h d hd i
    simp at this
    omega
  have lt : (pderiv i A).degreeOf i < A.degreeOf i := by
    apply (degreeOf_lt_iff pos).mpr
    intro d hd
    simpa using h d hd i
  refine ⟨fun k => (le k).trans_lt (fit k),?_⟩
  unfold rank
  cases i
  · exact Nat.add_lt_add_of_lt_of_le lt (le _)
  exact Nat.add_lt_add_of_le_of_lt (le _) lt

theorem some_partial {A : Bi} (n : A ≠ 0) {w : Bool → ℝ} (hw : eval w A = 0) :
    ∃ i, pderiv i A ≠ 0 := by
  by_contra! h
  have e : A = C (A.coeff 0) := by
    ext d
    by_cases z : d = 0
    · simp [z]
    have ex : ∃ i, d i ≠ 0 := by
      by_contra! no
      exact z (by ext i; exact no i)
    obtain ⟨i,hi⟩ := ex
    have l : Finsupp.single i 1 ≤ d := by
      intro j
      by_cases t : i = j
      · subst j
        simp; omega
      simp [Finsupp.single_eq_of_ne (Ne.symm t)]
    have a := coeff_pderiv (i := i) A (d - Finsupp.single i 1)
    rw [h,tsub_add_cancel_of_le l] at a
    have k : A.coeff d = 0 := (mul_eq_zero.mp a.symm).resolve_right (by positivity)
    simp [coeff_C,k,Ne.symm z]
  rw [e,eval_C] at hw
  exact n (e.trans (by rw [hw,map_zero]))

theorem chain {v : ℝ → ℝ} {t r : ℝ} (d : HasDerivAt v r t) (A : Bi) :
    HasDerivAt (fun u => eval (xy u (v u)) A)
      (eval (xy t (v t)) (pderiv false A) + eval (xy t (v t)) (pderiv true A)*r) t := by
  induction A using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add a b ha hb =>
    simp only [map_add]
    convert ha.add hb using 1; ring
  | mul_X a i ha =>
    simp only [pderiv_mul,map_add,map_mul,eval_X]
    cases i
    · convert ha.mul (hasDerivAt_id' t) using 1 <;> simp [xy,funext_iff]; ring
    convert ha.mul d using 1 <;> simp [xy,funext_iff]; ring

def top (u v : Bi) := (u-v)^2*((u+2*v)*(2*u+v))^2
def bot (u v : Bi) := (u^2+u*v+v^2)^3

theorem bounds {u v : Bi} (hu : Fits 4 u) (hv : Fits 4 v) :
    Fits 19 (top u v) ∧ Fits 19 (bot u v) := by
  have c (i : Bool) : (2:Bi).degreeOf i ≤ 0 := by
    rw [show (2:Bi) = C 2 by rw [map_ofNat],degreeOf_C]
  have sum {f g : Bi} {a b : ℕ} {i : Bool} (x : f.degreeOf i ≤ a) (y : g.degreeOf i ≤ b) :
      (f+g).degreeOf i ≤ max a b := (degreeOf_add_le i f g).trans (max_le_max x y)
  have mul {f g : Bi} {a b : ℕ} {i : Bool} (x : f.degreeOf i ≤ a) (y : g.degreeOf i ≤ b) :
      (f*g).degreeOf i ≤ a+b := (degreeOf_mul_le i f g).trans (Nat.add_le_add x y)
  have sq {f : Bi} {a : ℕ} {i : Bool} (x : f.degreeOf i ≤ a) :
      (f^2).degreeOf i ≤ 2*a := (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ x)
  constructor <;> intro i
  · have a := Nat.le_of_lt_succ (hu i)
    have b := Nat.le_of_lt_succ (hv i)
    exact Nat.lt_succ_of_le (mul (sq ((degreeOf_sub_le i u v).trans (max_le_max a b)))
      (sq (mul (sum a (mul (c i) b)) (sum (mul (c i) a) b))))
  have a := Nat.le_of_lt_succ (hu i)
  have b := Nat.le_of_lt_succ (hv i)
  exact Nat.lt_succ_of_le ((degreeOf_pow_le _ _ _).trans
    (Nat.mul_le_mul_left 3 (sum (sum (sq a) (mul a b)) (sq b))))

end Orchard.RealRows.TheoremC.Spectrum.Elim
