import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A sextic test for the ratio of consecutive root differences

Depressing a real cubic along the pencil gives a polynomial
z³ - 3 P z + Q. The coefficients P and Q have degrees at most
two and three in the direction parameter. A constant root ratio
would produce a polynomial root of degree at most one, and hence
a line in the original cubic.
-/

noncomputable section
open Polynomial Finset

namespace Orchard

structure PencilProfile where
  P : Polynomial ℝ
  Q : Polynomial ℝ
  degreeP : P.natDegree ≤ 2
  degreeQ : Q.natDegree ≤ 3
  free : ∀ R : Polynomial ℝ, R.natDegree ≤ 1 → R^3-3*P*R+Q ≠ 0

namespace PencilProfile

def ratio (a b : ℝ) : ℝ :=
  (a-b)^2*((a+2*b)*(2*a+b))^2/(a^2+a*b+b^2)^3

theorem ratio_swap (a b : ℝ) : ratio a b = ratio b a := by
  unfold ratio
  congr 1 <;> ring

@[simp] theorem ratio_self (a : ℝ) : ratio a a = 0 := by simp [ratio]

theorem ratio_root {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ s : ℝ, s^3*ratio a b-3*s+1=0 := by
  refine ⟨(a^2+a*b+b^2)/((a+2*b)*(2*a+b)),?_⟩
  unfold ratio
  field_simp
  ring

variable (p : PencilProfile)

theorem Q_ne : p.Q ≠ 0 := by
  simpa only [zero_pow (by decide : 3 ≠ 0),mul_zero,sub_zero,zero_add,natDegree_zero]
    using p.free 0 (by simp)

/-- If Q² is proportional to P³, then Q/P is itself an affine
polynomial. The ratio supplies the constant multiple giving a root. -/
theorem no_constant {k s : ℝ} (hs : s^3*k-3*s+1=0) :
    p.Q^2 ≠ C k * p.P^3 := by
  intro he
  have hn : p.P ≠ 0 := by
    intro hp
    rw [hp,zero_pow (by decide : 3 ≠ 0),mul_zero] at he
    exact (pow_ne_zero 2 p.Q_ne) he
  have hd : p.P ∣ p.Q := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    rw [he]
    exact ⟨C k*p.P,by ring⟩
  obtain ⟨R,hr⟩ := hd
  have hr' : R^2=C k*p.P := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    rw [← mul_pow,← hr,he]
    ring
  have hR : R.natDegree ≤ 1 := by
    have hh := (natDegree_C_mul_le k p.P).trans p.degreeP
    rw [← hr',natDegree_pow] at hh
    omega
  apply p.free (C s*R) ((natDegree_C_mul_le s R).trans hR)
  have hpoly := congrArg (C : ℝ →+* Polynomial ℝ) hs
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_zero] at hpoly
  rw [hr,show (C s*R)^3-3*p.P*(C s*R)+p.P*R =
      (C s^3*C k-3*C s+1)*p.P*R + C s^3*R*(R^2-C k*p.P) by ring,
    hr',hpoly]
  ring

def test (a b : ℝ) : Polynomial ℝ := p.Q^2-C (ratio a b)*p.P^3

theorem test_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : p.test a b ≠ 0 := by
  obtain ⟨_,hs⟩ := ratio_root ha hb
  exact sub_ne_zero.mpr (p.no_constant hs)

theorem test_degree (a b : ℝ) : (p.test a b).natDegree ≤ 6 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · rw [natDegree_pow]
    have := p.degreeQ
    omega
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_pow]
  have := p.degreeP
  omega

def Hits (a b u : ℝ) : Prop := p.Q.eval u ^ 2 = ratio a b * p.P.eval u ^ 3

theorem hits_swap {a b u : ℝ} (h : p.Hits a b u) : p.Hits b a u := by
  unfold Hits
  rw [ratio_swap]
  exact h

theorem hit_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (S : Finset ℝ)
    (hh : ∀ u ∈ S, p.Hits a b u) : S.card ≤ if a=b then 3 else 6 := by
  split
  · rename_i he
    subst b
    have hs : S ⊆ p.Q.roots.toFinset := by
      intro u hu
      have h := hh u hu
      rw [Hits,ratio_self,zero_mul] at h
      exact Multiset.mem_toFinset.mpr ((mem_roots p.Q_ne).mpr (sq_eq_zero_iff.mp h))
    exact (card_le_card hs).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans p.degreeQ))
  have hs : S ⊆ (p.test a b).roots.toFinset := by
    intro u hu
    rw [Multiset.mem_toFinset,mem_roots (p.test_ne ha hb),IsRoot.def,test,eval_sub,eval_mul,
      eval_C,eval_pow,eval_pow,sub_eq_zero]
    exact hh u hu
  exact (card_le_card hs).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (p.test_degree a b)))

end PencilProfile
end Orchard

#print axioms Orchard.PencilProfile.no_constant
#print axioms Orchard.PencilProfile.test_ne
#print axioms Orchard.PencilProfile.hit_bound
