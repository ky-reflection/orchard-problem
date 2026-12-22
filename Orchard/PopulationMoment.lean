import Orchard.RealRows
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A linear allowance for a family of large smooth sets

Take the actual smooth sets as rows. Each off-diagonal entry in their
Gram matrix is at most nine. Centre the incidence column sums at the
mean, clearing denominators throughout.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows

variable {S : Finset Point} {z : ℕ}

def multiplicityAt (S : Finset Point) (z : ℕ) (p : Point) : ℤ :=
  ∑ A ∈ labels S z, if p ∈ A then 1 else 0

def volume (S : Finset Point) (z : ℕ) : ℤ :=
  ∑ A ∈ labels S z, (A.card:ℤ)

theorem sum_membership {A : Finset Point} (ha : A ⊆ S) (f : Point → ℤ) :
    (∑ p ∈ S, (if p ∈ A then (1:ℤ) else 0)*f p) = ∑ p ∈ A, f p := by
  simp only [ite_mul,one_mul,zero_mul,← sum_filter]
  rw [show S.filter (fun p => p ∈ A) = A by
    ext p; exact mem_filter.trans ⟨And.right,fun h => ⟨ha h,h⟩⟩]

theorem across (S : Finset Point) (z : ℕ) (f : Point → ℤ) :
    ∑ p ∈ S, multiplicityAt S z p * f p = ∑ A ∈ labels S z, ∑ p ∈ A, f p := by
  simp only [multiplicityAt,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun A ha => sum_membership (subset (S := S) (d := z) ⟨A,ha⟩) f

theorem row_volume {A : Finset Point} (ha : A ∈ labels S z) :
    ∑ p ∈ A, multiplicityAt S z p ≤ (A.card:ℤ)-9+9*((labels S z).card:ℤ) := by
  unfold multiplicityAt
  rw [sum_comm]
  have he : (∑ B ∈ labels S z, ((if B=A then (A.card:ℤ)-9 else 0)+9)) =
      (A.card:ℤ)-9+9*((labels S z).card:ℤ) := by
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left ha,sum_const,nsmul_eq_mul,mul_comm]
  rw [← he]
  apply sum_le_sum
  intro B hb
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    show A.filter (fun p => p ∈ B) = A ∩ B by ext; simp]
  by_cases h : B=A
  · subst B
    simp
  rw [ite_eq_right h]
  have hi := inter_card_le (A := (⟨A,ha⟩ : Label S z)) (B := ⟨B,hb⟩)
    (fun heq => h (congrArg Subtype.val heq).symm)
  change (A ∩ B).card ≤ 9 at hi
  omega

theorem volume_sq (S : Finset Point) (z : ℕ) (hn : 0 < S.card) :
    volume S z ^ 2 ≤ (S.card:ℤ)*(volume S z - 9*((labels S z).card:ℤ) +
      9*((labels S z).card:ℤ)^2) := by
  have h₁ : ∑ p ∈ S, multiplicityAt S z p = volume S z := by
    simpa [volume] using across S z (fun _ => 1)
  have h₂ := sum_le_sum (s := labels S z) (fun _ => row_volume)
  rw [← across,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,← volume] at h₂
  have he := sum_nonneg (s := S) fun p _ =>
    sq_nonneg ((S.card:ℤ)*multiplicityAt S z p - volume S z)
  simp only [sub_sq,mul_pow,sum_add_distrib,sum_sub_distrib,← mul_sum,
    ← sum_mul,sum_const,nsmul_eq_mul,h₁] at he
  simp only [sq] at he
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < S.card by omega)
  linarith only [he,mul_le_mul_of_nonneg_left h₂ (sq_nonneg (S.card:ℤ))]

theorem linear_volume {n V L z : ℤ} (hn : 0 < n) (hl : 0 ≤ L)
    (hu : V ≤ (z+18)*L) (hz : 9*n ≤ z^2) (hp : 0 ≤ z)
    (hv : V^2 ≤ n*(V-9*L+9*L^2)) : 2*(V-z*L) ≤ n := by
  by_contra! h
  have hh := mul_nonneg hp hl
  have hh' : 0 < V + z*L := by linarith only [h,hn,hh]
  have hm := mul_lt_mul_of_pos_right h hh'
  have he := mul_le_mul_of_nonneg_right hz (sq_nonneg L)
  have h' := mul_le_mul_of_nonneg_left hu hn.le
  linarith only [he,hm,h',hv]

theorem population_excess (hn : 0 < S.card) (hz : 9*S.card ≤ z^2)
    (ha : ∀ A ∈ labels S z, A.card ≤ z+18) :
    2*(∑ A ∈ labels S z, (A.card-z)) ≤ S.card := by
  have h₀ (A : Finset Point) (hA : A ∈ labels S z) : z ≤ A.card := by
    obtain ⟨F,hF,rfl⟩ := mem_labels.mp hA
    exact hF.2.2
  have he : (((∑ A ∈ labels S z, (A.card-z)) : ℕ):ℤ) =
      volume S z - (z:ℤ)*((labels S z).card:ℤ) := by
    rw [Nat.cast_sum,sum_congr rfl (fun _ h => Nat.cast_sub (R := ℤ) (h₀ _ h)),
      sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm _ (z:ℤ)]
    rfl
  have hu := sum_le_sum (s := labels S z) fun _ h => Int.ofNat_le.mpr (ha _ h)
  rw [sum_const,nsmul_eq_mul,mul_comm,Nat.cast_add,Nat.cast_ofNat] at hu
  have h := linear_volume (z := z) (by omega) (by omega) hu (by exact_mod_cast hz)
    (by omega) (volume_sq S z hn)
  rw [← volume,← he] at h
  omega

end Orchard.RealRows

#print axioms Orchard.RealRows.row_volume
#print axioms Orchard.RealRows.volume_sq
#print axioms Orchard.RealRows.population_excess
