import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Orchard.PencilConnection
import Mathlib.Tactic.FinCases
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount

open MvPolynomial
abbrev Three := Fin 3
abbrev Expr (R : Type*) [CommRing R] := MvPolynomial Three R
variable {R : Type*} [CommRing R]

def orbit (q : Expr R) : Polynomial (Expr R) :=
  ∏ e : Equiv.Perm Three, (Polynomial.X - Polynomial.C (rename e q))

theorem invariant (q : Expr R) (n : ℕ) : IsSymmetric ((orbit q).coeff n) := by
  intro e
  change (rename e).toRingHom _ = _
  rw [← Polynomial.coeff_map]
  apply congrArg (fun p : Polynomial (Expr R) => p.coeff n)
  rw [orbit,Polynomial.map_prod]
  apply Fintype.prod_equiv (Equiv.mulLeft e)
  intro i
  rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  change Polynomial.X - Polynomial.C (rename e (rename i q)) = _
  rw [rename_rename]
  rfl

theorem descend (q : Expr R) (n : ℕ) :
    ∃ f : Expr R, ∀ (r : R →+* ℝ) (x : Three → ℝ),
      let E := eval₂Hom r x
      E ((orbit q).coeff n) =
        eval₂Hom r (fun i : Three => E (esymm Three R (i.val+1))) f := by
  obtain ⟨f,h⟩ := esymmAlgHom_surjective R (σ := Three) (n := 3) (by simp [Three])
    ⟨_, invariant q n⟩
  have a := congrArg Subtype.val h
  rw [esymmAlgHom_apply] at a
  refine ⟨f,?_⟩
  intro r x E
  change _ = (orbit q).coeff n at a
  rw [← a]
  clear a h
  induction f using MvPolynomial.induction_on with
  | C v => simp [E]
  | add A B ha hb => rw [map_add,map_add,map_add,ha,hb]
  | mul_X A i ha => rw [map_mul,map_mul,map_mul,ha,aeval_X,eval₂Hom_X']

def roots (p : PencilProfile) (t : ℝ) : Three → ℝ :=
  ![p.lower t,p.middle t,p.upper t]

theorem vieta {p : PencilProfile} {t : ℝ} (h : 0 < p.discr.eval t)
    (r : R →+* ℝ) (i : Three) :
    eval₂Hom r (roots p t) (esymm Three R (i.val+1)) =
      ![0,-3*p.P.eval t,-p.Q.eval t] i := by
  have m := MvPolynomial.prod_X_add_C_coeff R Three (2-i.val) (by simp [Three]; omega)
  rw [show Fintype.card Three - (2-i.val) = i.val+1 by simp [Three];omega] at m
  rw [← m,← Polynomial.coeff_map,Polynomial.map_prod]
  have v : (∏ i : Three, (Polynomial.X + Polynomial.C (roots p t i)) : Polynomial ℝ) =
      Polynomial.X^3 + Polynomial.C (-3*p.P.eval t)*Polynomial.X + Polynomial.C (-p.Q.eval t) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro x _
    have a := (PencilProfile.visible_of_pos h).factor (-x)
    simp [Three,roots,Fin.prod_univ_succ]
    unfold PencilProfile.value at a
    linear_combination a
  simp only [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,eval₂Hom_X']
  rw [v]
  fin_cases i <;> norm_num [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
    Polynomial.coeff_C,Polynomial.coeff_X]

end Orchard.ZeroCount
