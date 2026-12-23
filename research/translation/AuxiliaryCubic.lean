import research.translation.CubicMesh
import research.translation.SlopeJet
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
noncomputable section
open scoped Classical
open Finset
namespace Orchard.RealRows.TheoremC.Spectrum.Mesh

open Elim
open MvPolynomial

def ex (i : Idx) : Bool →₀ ℕ :=
  Finsupp.single false (powers i).1 + Finsupp.single true (powers i).2

theorem ex_inj : Function.Injective ex := by
  intro i j h
  have l := congrArg (fun f : Bool →₀ ℕ => f false) h
  have r := congrArg (fun f : Bool →₀ ℕ => f true) h
  have inj : ∀ i j : Idx, powers i = powers j → i = j := by decide
  exact inj i j (Prod.ext (by simpa [ex] using l) (by simpa [ex] using r))

def cubic (c : Idx → ℝ) : Bi :=
  ∑ j, MvPolynomial.C (c j) * ((MvPolynomial.X false)^(powers j).1 *
    (MvPolynomial.X true)^(powers j).2)

theorem cubic_nonzero {c : Idx → ℝ} (n : c ≠ 0) : cubic c ≠ 0 := by
  intro e
  apply n
  funext i
  have h := congrArg (fun P : Bi => P.coeff (ex i)) e
  simp only [cubic,MvPolynomial.coeff_sum,X_pow_eq_monomial,monomial_mul_monomial,
    C_mul_monomial,mul_one,coeff_monomial] at h
  change (∑ j, if ex j = ex i then c j else 0) = 0 at h
  simpa [ex_inj.eq_iff] using h

theorem cubic_degree (c : Idx → ℝ) : (cubic c).totalDegree ≤ 3 := by
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X_pow,totalDegree_X_pow]
  exact (show ∀ i : Idx, (powers i).1+(powers i).2 ≤ 3 by decide) i

variable {ι : Type*} [Fintype ι] {x y : ι → ℝ}

theorem common_cubic (big : 10 ≤ Fintype.card ι)
    (van : ∀ a : Idx → ι, Function.Injective a → (table (x ∘ a) (y ∘ a)).det = 0) :
    ∃ A : Bi, A ≠ 0 ∧ A.totalDegree ≤ 3 ∧
      ∀ i, MvPolynomial.eval (xy (x i) (y i)) A = 0 := by
  let v := fun i (j : Idx) => x i ^ (powers j).1 * y i ^ (powers j).2
  obtain ⟨κ,g,inj,sp,li⟩ := exists_linearIndependent' ℝ v
  let _ := li.finite
  let _ := Fintype.ofFinite κ
  have h : Fintype.card κ ≤ 10 := by simpa [Idx] using li.fintype_card_le_finrank
  obtain ⟨T,sub,_,len⟩ := exists_subsuperset_card_eq (subset_univ (univ.image g))
    (n := 10) (by rw [card_image_of_injective _ inj,card_univ]; exact h) (by rwa [card_univ])
  let f : Idx ≃ T := (equivFinOfCardEq len).symm
  let a := fun i => (f i).val
  obtain ⟨c,nc,zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (van a
    (fun _ _ e => f.injective (Subtype.ext e)))
  have z (i) : v i ⬝ᵥ c = 0 := by
    have m : v i ∈ Submodule.span ℝ (Set.range (v ∘ g)) := by
      rw [sp]
      exact Submodule.subset_span ⟨i,rfl⟩
    generalize v i = y at m ⊢
    induction m using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨j,rfl⟩ := hr
      obtain ⟨k,hk⟩ := f.surjective ⟨g j,sub (mem_image_of_mem g (mem_univ j))⟩
      have e : a k = g j := congrArg Subtype.val hk
      rw [Function.comp_apply,← e]
      exact congrFun zero k
    | zero => simp
    | add r s _ _ hr hs => rw [add_dotProduct,hr,hs,zero_add]
    | smul k r _ hr => rw [smul_dotProduct,hr,smul_zero]
  refine ⟨_,cubic_nonzero nc,cubic_degree c,fun i => ?_⟩
  rw [cubic,map_sum,← z i,dotProduct]
  exact sum_congr rfl fun j _ => by simp [v,xy,mul_comm]

theorem short_cubic (big : 10 ≤ Fintype.card ι) {U : Set ℝ} (seg : Set.OrdConnected U)
    (inj : Function.Injective x) (sub : ∀ i, x i ∈ U) {w L : ℝ}
    (dist : ∀ i j, |x i-x j| ≤ w)
    {m : ℕ} (hm : 0 < m) (mesh : ∀ i, ∃ a b : ℤ, (m:ℝ)*x i = a ∧ (m:ℝ)*y i = b)
    (F : Idx → ℕ → ℝ → ℝ)
    (nodes : ∀ i j, F j 0 (x i) = x i ^ (powers j).1 * y i ^ (powers j).2)
    (jet : ∀ j k, k < 9 → ∀ u ∈ U, HasDerivAt (F j k) (F j (k+1) u) u)
    (size : ∀ j k, k ≤ 9 → ∀ u ∈ U, |F j k u| ≤ (k.factorial:ℝ) * L^k)
    (short : (m:ℝ)^20 * ((Nat.factorial 10:ℝ)*(w*L)^45) < 1) :
    ∃ A : Bi, A ≠ 0 ∧ A.totalDegree ≤ 3 ∧ ∀ i, MvPolynomial.eval (xy (x i) (y i)) A = 0 := by
  choose g h hg hh using mesh
  apply common_cubic big
  intro a ha
  exact short_vanish (a := g ∘ a) (b := h ∘ a) hm (fun i => hg _) (fun i => hh _)
    (ten_upper (inj.comp ha) seg (fun i => sub _) (fun i j => dist _ _) F
      (fun i j => nodes _ _) jet size) short

#print axioms short_cubic

end Orchard.RealRows.TheoremC.Spectrum.Mesh
