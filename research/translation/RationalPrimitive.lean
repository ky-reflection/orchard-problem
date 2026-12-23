import Mathlib.RingTheory.EuclideanDomain
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination

noncomputable section
open Polynomial
namespace Orchard.RealRows.TheoremC.Spectrum.Primitive
variable {K : Type*} [Field K] [CharZero K] {a b P : K[X]}

/-- Cleared equation for the reduced fraction a / b. -/
def Equation (P a b : K[X]) : Prop :=
  2*P*(derivative a*b-a*derivative b) + derivative P*a*b = 2*b^2

private theorem constant_case (hp : P.natDegree = 3) (hb : b ≠ 0)
    (db : b.natDegree = 0) (h : Equation P a b) : False := by
  unfold Equation at h
  have ha : a ≠ 0 := by
    intro e
    rw [e] at h
    simp at h
    exact hb h
  have n : P ≠ 0 := by intro e; simp [e] at hp
  rw [derivative_eq_zero.mpr db] at h
  have e : derivative (P*a^2) = 2*a*b := by
    apply mul_right_cancel₀ hb
    rw [derivative_mul,derivative_pow]
    rw [show (2:ℕ)-1=1 by rfl,pow_one,show C ((2:ℕ):K) = 2 by rw [map_natCast]; norm_num]
    linear_combination a*h
  have v := congrArg natDegree e
  rw [natDegree_derivative,natDegree_mul n (pow_ne_zero _ ha),natDegree_pow,hp,
    natDegree_mul (mul_ne_zero (by norm_num) ha) hb,db] at v
  have l : (2*a).natDegree ≤ a.natDegree := by simpa only [map_ofNat] using natDegree_C_mul_le (2:K) a
  omega

set_option maxHeartbeats 1200000 in
theorem squarefree (hp : P.natDegree = 3) (hs : Squarefree P)
    (hb : b ≠ 0) (cop : IsCoprime b a) (h : Equation P a b) : False := by
  classical
  by_cases zero : b.natDegree = 0
  · exact constant_case hp hb zero h
  let g := EuclideanDomain.gcd b (derivative b)
  have gn : g ≠ 0 := fun hn => hb (zero_dvd_iff.mp (hn ▸ (EuclideanDomain.gcd_dvd_left b (derivative b)) : (0:K[X]) ∣ b))
  let d := b/g
  let e := derivative b/g
  have bd : g*d = b := EuclideanDomain.mul_div_cancel' gn (EuclideanDomain.gcd_dvd_left _ _)
  have be : g*e = derivative b := EuclideanDomain.mul_div_cancel' gn (EuclideanDomain.gcd_dvd_right _ _)
  have de : IsCoprime d e := by
    refine ⟨EuclideanDomain.gcdA b (derivative b),EuclideanDomain.gcdB b (derivative b),?_⟩
    apply mul_left_cancel₀ gn
    rw [mul_add,mul_left_comm g _ d,mul_left_comm g _ e,bd,be,mul_one]
    simpa only [mul_comm] using (EuclideanDomain.gcd_eq_gcd_ab b (derivative b)).symm
  have dn : d ≠ 0 := right_ne_zero_of_mul (bd.symm ▸ hb : g*d ≠ 0)
  have en : e ≠ 0 := right_ne_zero_of_mul (show g*e ≠ 0 by rw [be]; exact derivative_ne_zero.mpr zero)
  have deg : e.natDegree < d.natDegree := by
    have t := natDegree_derivative_lt zero
    rw [← be,← bd,natDegree_mul gn en,natDegree_mul gn dn] at t
    omega
  have db : d ∣ b := ⟨g,by rw [mul_comm,bd]⟩
  have da := cop.of_isCoprime_of_dvd_left db
  unfold Equation at h
  have eq : d*(2*P*derivative a+derivative P*a-2*b) = 2*a*(P*e) := by
    apply mul_left_cancel₀ gn
    rw [← mul_assoc,bd,mul_left_comm g (2*a),mul_left_comm g P,be]
    linear_combination h
  have cp : IsCoprime d (2:K[X]) := by
    refine ⟨0,C (2:K)⁻¹,?_⟩
    rw [zero_mul,zero_add,show (2:K[X]) = C 2 by rw [map_ofNat],← C_mul,inv_mul_cancel₀ (by norm_num),C_1]
  have dp : d ∣ P := de.dvd_of_dvd_mul_right
    ((cp.mul_right da).dvd_of_dvd_mul_left ⟨_,eq.symm⟩)
  obtain ⟨R,pr⟩ := dp
  have core : 2*P*derivative a + derivative P*a-2*b = 2*a*(R*e) := by
    apply mul_left_cancel₀ dn
    rw [eq,pr]; ring
  have x : d ∣ derivative P-2*R*e := by
    apply da.dvd_of_dvd_mul_right
    refine ⟨2*g-2*R*derivative a,?_⟩
    linear_combination core - 2*bd - 2*derivative a*pr
  have dv : d ∣ (derivative d-2*e)*derivative P := by
    obtain ⟨u,hu⟩ := x
    have y : derivative P = derivative d*R + d*derivative R := by rw [pr,derivative_mul]
    refine ⟨derivative d*u-2*e*derivative R,?_⟩
    linear_combination derivative d*hu - 2*e*y
  have sep : IsCoprime P (derivative P) := PerfectField.separable_iff_squarefree.mpr hs
  have small := (sep.of_isCoprime_of_dvd_left (show d ∣ P from ⟨R,pr⟩)).dvd_of_dvd_mul_right dv
  have j : derivative d - 2*e = 0 := by
    by_contra ne
    have k := natDegree_le_of_dvd small ne
    have v := natDegree_sub_le (derivative d) (2*e)
    have l : (2*e).natDegree ≤ e.natDegree := by simpa only [map_ofNat] using natDegree_C_mul_le (2:K) e
    have := natDegree_derivative_lt (show d.natDegree ≠ 0 by omega)
    omega
  have t : derivative (g*b) = 0 := by
    have z := congrArg derivative bd
    rw [derivative_mul] at z ⊢
    linear_combination g*z - g^2*j - 2*g*be - derivative g*bd
  have z := derivative_eq_zero.mp t
  rw [natDegree_mul gn hb] at z
  omega
end Orchard.RealRows.TheoremC.Spectrum.Primitive
