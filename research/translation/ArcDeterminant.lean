import research.translation.ArcDifferences
import Mathlib.Tactic.Positivity
noncomputable section
open scoped Classical
open Polynomial Finset
namespace Orchard.RealRows.TheoremC.Spectrum.Mesh

variable {n : ℕ}

def delta (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j ≤ i then (Lagrange.basis (Iic i) x j).coeff i.val else 0

theorem delta_mul (x : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (delta x * A) i j = diff x i (fun k => A k j) := by
  rw [Matrix.mul_apply,diff,Lagrange.interpolate_apply,← lcoeff_apply,map_sum]
  simp only [lcoeff_apply,delta,Matrix.of_apply,ite_mul,zero_mul,← sum_filter,coeff_C_mul]
  rw [show univ.filter (fun k => k ≤ i) = Iic i by ext; simp]
  exact sum_congr rfl fun k _ => mul_comm _ _

def gaps (x : Fin n → ℝ) (i : Fin n) := ∏ j ∈ (Iic i).erase i, (x i-x j)

theorem delta_det {x : Fin n → ℝ} (inj : Function.Injective x) :
    (delta x).det = (∏ i, gaps x i)⁻¹ := by
  have tri : (delta x).IsLowerTriangular := by
    intro i j h
    change i < j at h
    simp [delta,h.not_ge]
  rw [Matrix.det_of_isLowerTriangular _ tri,← prod_inv_distrib]
  apply prod_congr rfl
  intro i _
  have d := Lagrange.natDegree_basis inj.injOn (mem_Iic.mpr (le_refl i))
  rw [Fin.card_Iic,Nat.add_sub_cancel] at d
  simp only [delta,Matrix.of_apply,le_refl,ite_true]
  exact (congrArg (Lagrange.basis (Iic i) x i).coeff d.symm).trans
    (Lagrange.leadingCoeff_basis inj.injOn (mem_Iic.mpr (le_refl i)))

theorem gap_ne {x : Fin n → ℝ} (inj : Function.Injective x) (i : Fin n) : gaps x i ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hj => sub_ne_zero.mpr (inj.ne (mem_erase.mp hj).1.symm)

theorem det_bound (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (h : ∀ i j, |A i j| ≤ v i) : |A.det| ≤ n.factorial * ∏ i, v i := by
  rw [Matrix.det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  have b (σ : Equiv.Perm (Fin n)) :
      |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i| ≤ ∏ i, v i := by
    have s : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
    rw [abs_mul,s,one_mul,Finset.abs_prod]
    calc
      _ ≤ ∏ i, v (σ i) := prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => h _ _
      _ = _ := Equiv.prod_comp σ v
  simpa only [card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_card_nsmul univ _ _ (fun σ _ => b σ)

theorem determinant_estimate {x : Fin n → ℝ} (inj : Function.Injective x)
    (A : Matrix (Fin n) (Fin n) ℝ) {w : ℝ} (dist : ∀ i j, |x i-x j| ≤ w)
    (v : Fin n → ℝ) (bound : ∀ i j, |diff x i (fun k => A k j)| ≤ v i) :
    |A.det| ≤ n.factorial * ∏ i, (w^i.val * v i) := by
  have nz : (∏ i, gaps x i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => gap_ne inj i)
  have eq : A.det = (∏ i, gaps x i)*(delta x * A).det := by
    rw [Matrix.det_mul,delta_det inj,mul_inv_cancel_left₀ nz]
  rw [eq,abs_mul]
  apply (mul_le_mul_of_nonneg_left (det_bound _ v
    (fun i j => by rw [delta_mul]; exact bound i j)) (abs_nonneg _)).trans
  have g : |∏ i, gaps x i| ≤ ∏ i : Fin n, w^i.val := by
    rw [Finset.abs_prod]
    apply prod_le_prod₀ (fun i _ => abs_nonneg _)
    intro i _
    rw [gaps,Finset.abs_prod]
    apply (prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => dist i j)).trans
    rw [prod_const,card_erase_of_mem (mem_Iic.mpr (le_refl i)),Fin.card_Iic,Nat.add_sub_cancel]
  rw [prod_mul_distrib,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g
    (prod_nonneg fun i _ => (abs_nonneg _).trans (bound i i))) (by positivity)

end Orchard.RealRows.TheoremC.Spectrum.Mesh
