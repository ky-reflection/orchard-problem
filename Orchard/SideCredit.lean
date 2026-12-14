import Orchard.SideRefund

/-!
# A joint allowance for base and side requests

A base triangle requests two frozen directions. A side triangle
requests one, unless it already received a discarded mark. The two
classes of triangles are disjoint. At any frozen direction the total
of the two request types is at most four, on the antipodal lift.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular ArrangementRuns)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S A : Finset Point} {p q x r : Point}

def feeCount (S A : Finset Point) : ℕ :=
  ∑ r ∈ S, ∑ l ∈ frozenLines S r, if A ∈ fees S r l then 1 else 0

theorem base_fee (hs : Spans S) (hf : Face S A p x q) (hr : Regular S p x r)
    (hx : ¬ Good S (flip A x)) (hp : ¬ Good S (flip A p)) :
    A ∈ fees S r (line p x) := by
  refine mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
    ⟨hf.tri.1,hf.tri,p,x,hf.first,hf.second,hr,rfl⟩,?_⟩)
  intro t ht hl
  rcases hf.cases ht with rfl|rfl|rfl
  exacts [hp,hx,(hf.outside hs hl).elim]

theorem pending_fees (hs : Spans S) (hn : maxLine S + 4 < S.card) (ha : A ∈ pending S) :
    2 ≤ feeCount S A := by
  unfold feeCount
  obtain ⟨p,q,x,f,hp,hq,hx,h₁,h₂⟩ := pending_shape hs hn ha
  obtain ⟨r,hr⟩ := Regular.third (sides_subset _ _ f.first) (sides_subset _ _ f.third) f.pr h₁
  obtain ⟨s,hu⟩ := Regular.third (sides_subset _ _ f.second) (sides_subset _ _ f.third) f.qr h₂
  have hne := f.cycle.cycle.different hs hr.swap hu.swap
  have hh : ¬ Good S (flip A x) := fun h => hx h.1
  have hl := frozen_line hs f.swap hr hh hp
  have hk := frozen_line hs f.cycle hu hh hq
  have hsub : ({r,s} : Finset Point) ⊆ S := insert_subset hr.r_mem (singleton_subset_iff.mpr hu.r_mem)
  apply le_trans _ (sum_le_sum_of_subset hsub)
  rw [sum_pair hne,show (2 : ℕ) = 1+1 from rfl]
  refine Nat.add_le_add ?_ ?_
  · apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hl)
    rw [ite_eq_left (base_fee hs f.swap hr hh hp)]
  · apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hk)
    rw [ite_eq_left (base_fee hs f.cycle hu hh hq)]

theorem side_fee (hs : Spans S) (ha : A ∈ sideDemand S) (hn : A ∉ refunded S) :
    1 ≤ feeCount S A := by
  obtain ⟨x,hx,l,hl,h⟩ := side_payment hs ha hn
  unfold feeCount
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hx)
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hl)
  rw [ite_eq_left (show A ∈ fees S x l from mem_union_right _ h)]

theorem sum_fees (U : Finset (Finset Point)) :
    (∑ A ∈ U, feeCount S A) ≤ 4 * frozenCount S := by
  rw [frozenCount,mul_sum]
  unfold feeCount
  rw [sum_comm]
  apply sum_le_sum
  intro r hr
  rw [sum_comm,mul_comm,← sum_const_nat (s := frozenLines S r) (f := fun _ => 4) (fun _ _ => rfl)]
  apply sum_le_sum
  intro l hl
  obtain ⟨ht,hm,_⟩ := mem_filter.mp hl
  rw [← sum_filter,← card_eq_sum_ones]
  exact le_trans (card_le_card fun _ h => (mem_filter.mp h).2)
    (fees_le ht (mem_pointsOn.mpr ⟨hr,hm⟩))

theorem pending_side_disjoint (S : Finset Point) : Disjoint (pending S) (sideDemand S) := by
  apply disjoint_left.mpr
  intro A ha hb
  exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hb).1).1).2
    (mem_sdiff.mp (mem_filter.mp ha).1).1

theorem combined_fees (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    2 * (pending S).card + (sideDemand S).card ≤ 4 * frozenCount S + (discarded S).card := by
  let U := sideDemand S \ refunded S
  have h₁ := sum_le_sum (s := pending S) fun _ ha => pending_fees hs hn ha
  have h₂ := sum_le_sum (s := U) fun _ ha => side_fee hs (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2
  have hd : Disjoint (pending S) U := (pending_side_disjoint S).mono_right sdiff_subset
  have h₃ := sum_fees (S := S) (pending S ∪ U)
  rw [sum_union hd] at h₃
  rw [sum_const,smul_eq_mul] at h₁ h₂
  have h₄ : U.card + (sideDemand S ∩ refunded S).card = (sideDemand S).card :=
    card_sdiff_add_card_inter _ _
  have h₅ : (sideDemand S ∩ refunded S).card ≤ (discarded S).card :=
    (card_le_card inter_subset_right).trans card_image_le
  omega

theorem side_credit (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    ∃ c : ArrangementRuns S, 2 * total c.system.pivots Pivot.charge +
      6 * ((pending S).card : ℤ) + 3 * ((sideDemand S).card : ℤ) ≤
      2 * (2 * (badCorners S : ℤ) + 6 * ((broken S 0).card : ℤ) + 4 * (exits S : ℤ) +
        6 * (freeSides S : ℤ) + 2 * (defects S : ℤ) - 8 * (mass S : ℤ)) := by
  obtain ⟨c,hc⟩ := frozen_credit hs
  rw [← Nat.cast_sum] at hc
  have := next_total hs
  have := combined_fees hs hn
  exact ⟨c,by omega⟩

end Orchard.Dual

#print axioms Orchard.Dual.pending_fees
#print axioms Orchard.Dual.side_fee
#print axioms Orchard.Dual.sum_fees
#print axioms Orchard.Dual.combined_fees
#print axioms Orchard.Dual.side_credit
