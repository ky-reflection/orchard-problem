import Orchard.PopulationMoment
import Orchard.FamilyBudget

/-!
# Charging a size-dependent supplement to the smooth sets

A strip may spend a little more than its basic allowance if its
support is unusually large. All occurrences at a pivot on that
support share a single supplement.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows

def supplement (z D : ℕ) (A : Finset Point) := D*(A.card-z)/A.card

def atPoint (S : Finset Point) (z : ℕ) (p : Point) :=
  (labels S z).filter fun A => p ∈ A

def extraAt (S : Finset Point) (z D : ℕ) (p : Point) :=
  ∑ A ∈ atPoint S z p, supplement z D A

theorem sum_extra (S : Finset Point) (z D : ℕ) :
    (∑ p ∈ S, extraAt S z D p) ≤ D * ∑ A ∈ labels S z, (A.card - z) := by
  simp only [extraAt,atPoint,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro A hA
  have ha : A ⊆ S := subset (S := S) (d := z) ⟨A,hA⟩
  rw [← sum_filter,show S.filter (fun p => p ∈ A) = A by
    ext; exact mem_filter.trans ⟨And.right,fun h => ⟨ha h,h⟩⟩,sum_const,smul_eq_mul,mul_comm]
  exact Nat.div_mul_le_self _ _

theorem extra_bound {S : Finset Point} {z : ℕ} (D : ℕ)
    (hn : 0 < S.card) (hz : 9*S.card ≤ z^2)
    (ha : ∀ A ∈ labels S z, A.card ≤ z+18) :
    2*(∑ p ∈ S, extraAt S z D p) ≤ D*S.card := by
  apply le_trans (Nat.mul_le_mul_left 2 (sum_extra S z D))
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (population_excess hn hz ha)

end Orchard.RealRows

#print axioms Orchard.RealRows.sum_extra
#print axioms Orchard.RealRows.extra_bound
