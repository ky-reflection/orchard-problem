import Orchard.QuadFees
import Orchard.TripleCredit

/-!
# Shared credit for quadrilateral and other side requests

At most four side requests share a frozen direction. By the
quadrilateral obstruction at most two may claim an additional unit.
A discarded mark pays two units and hence suffices for either kind
of side request. The previous base credit is preserved in full.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (ArrangementRuns)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S A : Finset Point} {r : Point} {l : Set Point}

def rimWeight (S : Finset Point) (r : Point) (l : Set Point) : ℕ :=
  9 * (tripleBase S r l).card + 4 * (sideFees S r l).card + 4 * (hotFees S r l).card

theorem rim_weight (hs : Spans S) (hn : maxLine S + 6 < S.card) (hl : l ∈ tripleLines S) :
    (∑ r ∈ pointsOn S l, if Frozen S r l then rimWeight S r l else 0) ≤
      24 * ∑ r ∈ pointsOn S l, if Frozen S r l then 1 else 0 := by
  by_cases h : LiveVertex S l
  · rw [mul_sum]
    apply sum_le_sum
    intro r hr
    have hw : rimWeight S r l ≤ 24 := by
      unfold rimWeight
      have hh := hotFees_le hs hn hl hr
      by_cases he : (sideFees S r l).Nonempty
      · obtain ⟨B,hb⟩ := he
        have hz : tripleBase S r l = ∅ := eq_empty_of_forall_notMem fun _ hm =>
          fees_exclusive hb (mem_filter.mp hm).1
        rw [hz,card_empty]
        have := sideFees_le hl hr
        omega
      · have hu : (hotFees S r l).card ≤ (sideFees S r l).card := card_filter_le _ _
        rw [not_nonempty_iff_eq_empty.mp he,card_empty] at hu ⊢
        have := h.base_two hs hl hr
        omega
    split <;> omega
  have he (r : Point) : rimWeight S r l = 3 * sectorWeight S r l := by
    have hz : sideFees S r l = ∅ := eq_empty_of_forall_notMem fun _ ha => h (live_of_side ha)
    simp [rimWeight,sectorWeight,hotFees,hz]
    omega
  have hh := Nat.mul_le_mul_left 3 (sector_weight hs hl)
  rw [← mul_assoc,show 3 * 8 = (24 : ℕ) by decide,mul_sum] at hh
  simpa only [he,mul_ite,mul_zero] using hh

theorem total_rim_weight (hs : Spans S) (hn : maxLine S + 6 < S.card) :
    9 * (∑ r ∈ S, ∑ l ∈ frozenLines S r, (tripleBase S r l).card) +
    4 * (∑ r ∈ S, ∑ l ∈ frozenLines S r, (sideFees S r l).card) +
    4 * (∑ r ∈ S, ∑ l ∈ frozenLines S r, (hotFees S r l).card) ≤ 24 * frozenCount S := by
  have h := sum_le_sum (s := tripleLines S) fun _ hl => rim_weight hs hn hl
  rw [← mul_sum,← frozen_sum S (rimWeight S),← frozen_sum S (fun _ _ => 1)] at h
  simpa only [rimWeight,frozenCount,sum_add_distrib,← mul_sum,← card_eq_sum_ones] using h

theorem hot_claim (hs : Spans S) (ha : A ∈ hotSide S) (hn : A ∉ refunded S) :
    1 ≤ claimCount S (hotFees S) A := by
  obtain ⟨x,hx,l,hl,h⟩ := hot_payment hs ha hn
  unfold claimCount
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hx)
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hl)
  rw [ite_eq_left h]

theorem rim_claims (hs : Spans S) (hn : maxLine S + 6 < S.card) :
    9 * (pending S).card + 2 * (sideDemand S).card + 2 * (hotSide S).card ≤
      12 * frozenCount S + 4 * (discarded S).card := by
  let U := sideDemand S \ refunded S
  let V := hotSide S \ refunded S
  have h₁ := (sum_le_sum (s := pending S) fun _ ha => pending_claims hs (by omega) ha).trans
    (sum_claims S (pending S) (tripleBase S))
  have h₂ := (sum_le_sum (s := U) fun _ ha =>
    side_claim hs (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2).trans (sum_claims S U (sideFees S))
  have h₃ := (sum_le_sum (s := V) fun _ ha =>
    hot_claim hs (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2).trans (sum_claims S V (hotFees S))
  rw [sum_const,smul_eq_mul] at h₁ h₂ h₃
  have h := total_rim_weight hs hn
  have h₄ : U.card + (sideDemand S ∩ refunded S).card = (sideDemand S).card :=
    card_sdiff_add_card_inter _ _
  have h₅ : V.card + (hotSide S ∩ refunded S).card = (hotSide S).card :=
    card_sdiff_add_card_inter _ _
  have h₆ : (sideDemand S ∩ refunded S).card ≤ (discarded S).card :=
    (card_le_card inter_subset_right).trans card_image_le
  have h₇ : (hotSide S ∩ refunded S).card ≤ (discarded S).card :=
    (card_le_card inter_subset_right).trans card_image_le
  omega

theorem quad_credit (hs : Spans S) (hn : maxLine S + 6 < S.card) :
    ∃ c : ArrangementRuns S, 2 * total c.system.pivots Pivot.charge +
      9 * ((pending S).card : ℤ) + 2 * ((sideDemand S).card : ℤ) + 2 * ((hotSide S).card : ℤ) ≤
      2 * (2 * (badCorners S : ℤ) + 6 * ((broken S 0).card : ℤ) + 4 * (exits S : ℤ) +
        6 * (freeSides S : ℤ) + 2 * (defects S : ℤ) - 8 * (mass S : ℤ)) := by
  obtain ⟨c,hc⟩ := frozen_credit hs
  rw [← Nat.cast_sum] at hc
  have := next_total hs
  have := rim_claims hs hn
  exact ⟨c,by omega⟩

end Orchard.Dual

#print axioms Orchard.Dual.rim_weight
#print axioms Orchard.Dual.total_rim_weight
#print axioms Orchard.Dual.rim_claims
#print axioms Orchard.Dual.quad_credit
