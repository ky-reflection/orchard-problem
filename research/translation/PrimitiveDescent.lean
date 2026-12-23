import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Polynomial Differential
namespace Orchard.RealRows.TheoremC.Spectrum

/-- The mean of the conjugates gives a primitive in the base field. -/
theorem primitive_descent {K L : Type*} [Field K] [CharZero K] [Differential K]
    [Field L] [Differential L] [Algebra K L] [DifferentialAlgebra K L]
    {u : L} {f : K} (hu : IsAlgebraic K u) (h : u′ = algebraMap K L f) :
    ∃ g : K, g′ = f := by
  let p := minpoly K u
  have m : p.Monic := minpoly.monic hu.isIntegral
  have pos : 0 < p.natDegree := minpoly.natDegree_pos hu.isIntegral
  let Q := mapCoeffs p + derivative p * C f
  have zero : aeval u Q = 0 := by
    have z := deriv_aeval_eq u p
    rw [show aeval u p = 0 from minpoly.aeval K u,map_zero,h] at z
    simpa only [Q,map_add,map_mul,aeval_C] using z.symm
  have e : Q = 0 := by
    by_contra ne
    have le : p.natDegree ≤ Q.natDegree := natDegree_le_of_dvd (minpoly.dvd K u zero) ne
    apply leadingCoeff_ne_zero.mpr ne
    rw [← coeff_natDegree]
    change (mapCoeffs p + derivative p * C f).coeff Q.natDegree = 0
    rw [coeff_add,coeff_mapCoeffs,coeff_mul_C,coeff_derivative]
    rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < Q.natDegree+1 by omega)]
    rcases le.eq_or_lt with a|a
    · rw [← a,m.coeff_natDegree]; simp
    rw [coeff_eq_zero_of_natDegree_lt a]; simp
  let n := p.natDegree
  have hn : n-1+1 = n := Nat.sub_add_cancel pos
  have k := congrArg (fun z : K[X] => z.coeff (n-1)) e
  simp only [Q,coeff_add,coeff_mapCoeffs,coeff_mul_C,coeff_derivative,coeff_zero,hn] at k
  have a : ((n-1:ℕ):K)+1 = (n:K) := by exact_mod_cast hn
  rw [a,show p.coeff n = 1 from m.coeff_natDegree,one_mul] at k
  refine ⟨-p.coeff (n-1)/(n:K),?_⟩
  have nz : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  have eq := eq_neg_of_add_eq_zero_left k
  rw [Derivation.leibniz_div,map_neg,eq]
  simp
  field_simp

end Orchard.RealRows.TheoremC.Spectrum
