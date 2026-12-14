import Orchard.PencilRatio

/-!
# Depressing the cubic along a pencil

The leading coefficient is the value at the centre of projection
and is nonzero. The change of root variable is affine in the
direction parameter, so an affine root after the change would
still give a line in the original coordinates.
-/

noncomputable section
open Polynomial

namespace Orchard

structure PencilPolynomial where
  lead : ℝ
  nonzero : lead ≠ 0
  quad : Polynomial ℝ
  linear : Polynomial ℝ
  const : Polynomial ℝ
  degree₂ : quad.natDegree ≤ 1
  degree₁ : linear.natDegree ≤ 2
  degree₀ : const.natDegree ≤ 3

namespace PencilPolynomial

variable (p : PencilPolynomial)

def atRoot (t x : ℝ) : ℝ :=
  p.lead*x^3 + p.quad.eval t*x^2 + p.linear.eval t*x + p.const.eval t

def center (t x : ℝ) : ℝ := 3*p.lead*x+p.quad.eval t

def P : Polynomial ℝ := p.quad^2-C (3*p.lead)*p.linear

def Q : Polynomial ℝ :=
  C 2*p.quad^3-C (9*p.lead)*(p.quad*p.linear)+C (27*p.lead^2)*p.const

theorem degreeP : p.P.natDegree ≤ 2 := by
  apply (natDegree_sub_le _ _).trans
  refine max_le ?_ ((natDegree_C_mul_le _ _).trans p.degree₁)
  rw [natDegree_pow]
  have := p.degree₂
  omega

theorem degreeQ : p.Q.natDegree ≤ 3 := by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
    ((natDegree_C_mul_le _ _).trans p.degree₀)
  · apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_pow]
    have := p.degree₂
    omega
  apply (natDegree_C_mul_le _ _).trans
  exact natDegree_mul_le.trans (Nat.add_le_add p.degree₂ p.degree₁)

theorem depress (t x : ℝ) :
    p.center t x^3 - 3*p.P.eval t*p.center t x + p.Q.eval t =
      27*p.lead^2*p.atRoot t x := by
  simp only [center,P,Q,atRoot,eval_add,eval_sub,eval_mul,eval_C,eval_pow]
  ring

def NoLine : Prop := ∀ a b : ℝ, ∃ t : ℝ, p.atRoot t (a+t*b) ≠ 0

theorem free (h : p.NoLine) (R : Polynomial ℝ) (hd : R.natDegree ≤ 1) :
    R^3-3*p.P*R+p.Q ≠ 0 := by
  intro he
  have hr : (R-p.quad).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le hd p.degree₂)
  let a := (R-p.quad).coeff 0/(3*p.lead)
  let b := (R-p.quad).coeff 1/(3*p.lead)
  obtain ⟨t,ht⟩ := h a b
  have hu := congrArg (eval t) (eq_X_add_C_of_natDegree_le_one hr)
  simp only [eval_sub,eval_add,eval_mul,eval_C,eval_X] at hu
  have hc : p.center t (a+t*b) = R.eval t := by
    have hn := p.nonzero
    unfold center a b
    field_simp
    linarith only [hu]
  have hv := congrArg (eval t) he
  simp only [eval_add,eval_sub,eval_mul,eval_ofNat,eval_pow,eval_zero] at hv
  have hh := p.depress t (a+t*b)
  rw [hc,hv] at hh
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ p.nonzero)) ht) hh.symm

def profile (h : p.NoLine) : PencilProfile := ⟨p.P,p.Q,p.degreeP,p.degreeQ,p.free h⟩

end PencilPolynomial
end Orchard

#print axioms Orchard.PencilPolynomial.depress
#print axioms Orchard.PencilPolynomial.free
