import research.translation.RootOrbit
noncomputable section
open scoped Classical
open Finset Filter Set Topology
namespace Orchard.ZeroCount
variable {ι : Type}
abbrev Fn (ι : Type) := ι → ℝ → ℝ
abbrev Co (ι : Type) := Polynomial (ι → ℝ)
structure Family (ι : Type) where
  p : ι → PencilProfile
  lo : ι → ℝ
  hi : ι → ℝ
  pos : ∀ i t, t ∈ Ioo (lo i) (hi i) → 0 < (p i).discr.eval t
namespace Family
variable (W : Family ι)
def dom (i : ι) := Ioo (W.lo i) (W.hi i)
def root (j : Three) : Fn ι := fun i t => roots (W.p i) t j

open Polynomial

def spec (i : ι) (t : ℝ) : Co ι →+* ℝ :=
  (evalRingHom t).comp (mapRingHom (Pi.evalRingHom _ i))
def read (i : ι) (t : ℝ) := MvPolynomial.eval₂Hom (spec i t) (roots (W.p i) t)
def encode (g : ι → ℝ[X]) (d : ℕ) : Co ι :=
  ∑ j ∈ Finset.range (d+1), C (fun i => (g i).coeff j)*X^j

theorem encoded (g : ι → ℝ[X]) (d : ℕ) (h : ∀ i, (g i).natDegree ≤ d) (i : ι) (t : ℝ) :
    spec i t (encode g d) = (g i).eval t := by
  have e : (encode g d).map (Pi.evalRingHom _ i) = g i := by
    rw [encode,Polynomial.map_sum]
    simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
      Pi.evalRingHom_apply]
    exact ((g i).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (h i))).symm
  exact congrArg (eval t) e

def vp : Three → Co ι := ![0,-3*encode (fun i => (W.p i).P) 2,-encode (fun i => (W.p i).Q) 3]

theorem elem (i : ι) (t : ℝ) (h : t ∈ W.dom i) (j : Three) :
    W.read i t (MvPolynomial.esymm Three (Co ι) (j.val+1)) = spec i t (W.vp j) := by
  rw [read,vieta (W.pos i t h)]
  have P := encoded (fun i => (W.p i).P) 2 (fun i => (W.p i).degreeP) i t
  have Q := encoded (fun i => (W.p i).Q) 3 (fun i => (W.p i).degreeQ) i t
  fin_cases j <;> simp [vp,P,Q,map_ofNat]

theorem orbit_coeff (q : Expr (Co ι)) (n : ℕ) :
    ∃ a : Co ι, ∀ i t, t ∈ W.dom i →
      ((orbit q).map (W.read i t)).coeff n = spec i t a := by
  obtain ⟨f,h⟩ := descend q n
  refine ⟨MvPolynomial.eval W.vp f,?_⟩
  intro i t ht
  rw [coeff_map,read,h]
  change MvPolynomial.eval₂Hom (spec i t)
    (fun j => W.read i t (MvPolynomial.esymm Three (Co ι) (j.val+1))) f = _
  simp_rw [W.elem i t ht]
  clear h
  induction f using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.eval₂Hom_C]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | mul_X a j ha => rw [map_mul,map_mul,map_mul,ha,MvPolynomial.eval_X,MvPolynomial.eval₂Hom_X']

theorem characteristic (q : Expr (Co ι)) :
    ∃ c : ℕ → Co ι, c 6 = 1 ∧ ∀ i t, t ∈ W.dom i →
      ∑ j ∈ Finset.range 7, spec i t (c j) * (W.read i t q)^j = 0 := by
  choose c hc using W.orbit_coeff q
  refine ⟨fun j => if j = 6 then 1 else c j,by simp,?_⟩
  intro i t ht
  let _ : Nonempty ι := ⟨i⟩
  let P := (orbit q).map (W.read i t)
  have mon : (orbit q).Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have nd : (orbit q).natDegree = 6 := by
    rw [orbit,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [Fintype.card_perm,Three,Nat.factorial]
  have z : P.eval (W.read i t q) = 0 := by
    unfold P orbit
    rw [Polynomial.map_prod,eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : Equiv.Perm Three))
    have eq : (evalRingHom q) (X-C q) = 0 := by
      rw [_root_.map_sub]; simp
    simp [show (⇑(1 : Equiv.Perm Three)) = id from rfl]
    exact (congrArg (W.read i t) eq).trans (map_zero _)
  have e : P.natDegree = 6 := (mon.natDegree_map _).trans nd
  conv_rhs => rw [← z]
  conv_rhs => arg 2; rw [P.as_sum_range_C_mul_X_pow' (n := 7) (by omega)]
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_mul,eval_C,eval_pow,eval_X]
  dsimp only
  split
  · rename_i a
    have k : P.coeff 6 = 1 := e ▸ (mon.map _).coeff_natDegree
    rw [a,map_one,k]
  exact congrArg (· * (W.read i t q)^j) (hc j i t ht).symm

end Family
end Orchard.ZeroCount
