import Orchard.DefectHoles

/-!
# Cancellation of reverse scores

The two sums of scores over all ordered pairs coincide, including
when some pivots lie on high lines. Only the fixed portion of the
payment is omitted at those pivots.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S : Finset Point}

theorem reverse_sum (S : Finset Point) (w : Point → Point → ℤ) :
    (∑ p ∈ S, ∑ q ∈ S.erase p, w q p) = ∑ p ∈ S, ∑ q ∈ S.erase p, w p q := by
  have h (f : Point → Point → ℤ) :
      (∑ p ∈ S, ∑ q ∈ S.erase p, f p q) =
      (∑ p ∈ S, ∑ q ∈ S, f p q) - ∑ p ∈ S, f p p := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    exact eq_sub_of_add_eq (sum_erase_add _ _ hp)
  rw [h (fun p q => w q p), h w,sum_comm (f := fun p q => w q p)]

theorem ordered_cost (S : Finset Point) (f w : Point → Point → ℤ) (K : ℤ)
    (h : ∀ p ∈ S, ∀ q ∈ S.erase p,
      (if p ∈ highPoints S then 0 else K) + w q p - w p q ≤ f p q) :
    ((S.card:ℤ) - (highPoints S).card) * (((S.card:ℤ) - 1)*K) ≤
      ∑ p ∈ S, ∑ q ∈ S.erase p, f p q := by
  have hc : (∑ p ∈ S, ∑ _q ∈ S.erase p, if p ∈ highPoints S then (0:ℤ) else K) =
      ((S.card:ℤ) - (highPoints S).card) * (((S.card:ℤ) - 1)*K) := by
    have he (p : Point) (hp : p ∈ S) :
        (∑ _q ∈ S.erase p, if p ∈ highPoints S then (0:ℤ) else K) =
          if p ∉ highPoints S then ((S.card:ℤ)-1)*K else 0 := by
      rw [sum_const,nsmul_eq_mul,show ((S.erase p).card : ℤ) = (S.card:ℤ)-1 by
        have := card_erase_add_one hp; omega]
      split_ifs <;> ring
    rw [sum_congr rfl he,← sum_filter]
    rw [show S.filter (fun p => p ∉ highPoints S) = S \ highPoints S by
      ext; simp only [mem_filter,mem_sdiff],sum_const,nsmul_eq_mul,clean_count]
  have ht := sum_le_sum fun p hp => sum_le_sum (h p hp)
  simp only [sum_sub_distrib,sum_add_distrib] at ht
  rw [hc,reverse_sum S w] at ht
  omega

theorem ArrangementRuns.reverse_bill (c : ArrangementRuns S)
    (f w : Point → Point → ℤ) (K b C : ℤ)
    (h : ∀ p ∈ S, ∀ q ∈ S.erase p,
      (if p ∈ highPoints S then 0 else K) + w q p - w p q ≤ f p q)
    (hu : ∀ p ∈ S, 8 * (∑ q ∈ S.erase p, f p q) + b*(defectDegree S p : ℤ) ≤
      C * (c.system.pivot p).charge) :
    8 * (((S.card:ℤ) - (highPoints S).card) * (((S.card:ℤ)-1)*K)) +
      b * (2*(defects S:ℤ)) ≤ C * total c.system.pivots Pivot.charge := by
  have hl := ordered_cost S f w K h
  have hh := sum_le_sum hu
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← Nat.cast_sum,sum_defectDegree,
    Nat.cast_mul,Nat.cast_ofNat,← System.total_charge] at hh
  omega

end Orchard.RealRows

#print axioms Orchard.RealRows.reverse_sum
#print axioms Orchard.RealRows.ordered_cost
#print axioms Orchard.RealRows.ArrangementRuns.reverse_bill
