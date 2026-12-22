import Orchard.FollowingRuns
import Orchard.QuadCredit

/-!
# Three units per selected side triangle

Retain the full base credit. A selected side request is paid by
either its discarded mark or a frozen direction at which at most
two of these requests can occur. Both resources now suffice to
pay three units per request.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (ArrangementRuns)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S : Finset Point} {l : Set Point}

abbrev FeeFamily := Point → Set Point → Finset (Finset Point)

structure PaidTwice (S : Finset Point) (T : FeeFamily) : Prop where
  sub : ∀ x l, T x l ⊆ sideFees S x l
  two : ∀ ⦃l⦄, l ∈ tripleLines S → ∀ ⦃x⦄, x ∈ pointsOn S l → (T x l).card ≤ 2

def chosenWeight (S : Finset Point) (T : FeeFamily) (r : Point) (l : Set Point) : ℕ :=
  3 * (tripleBase S r l).card + 4 * (T r l).card

namespace PaidTwice

variable {T : FeeFamily} (h : PaidTwice S T)
include h

theorem at_line (hs : Spans S) (hl : l ∈ tripleLines S) :
    (∑ r ∈ pointsOn S l, if Frozen S r l then chosenWeight S T r l else 0) ≤
      8 * ∑ r ∈ pointsOn S l, if Frozen S r l then 1 else 0 := by
  by_cases hv : LiveVertex S l
  · rw [mul_sum]
    apply sum_le_sum
    intro r hr
    have hw : chosenWeight S T r l ≤ 8 := by
      unfold chosenWeight
      by_cases he : (T r l).Nonempty
      · obtain ⟨B,hb⟩ := he
        have hz : tripleBase S r l = ∅ := eq_empty_of_forall_notMem fun _ hm =>
          fees_exclusive (h.sub _ _ hb) (mem_filter.mp hm).1
        rw [hz,card_empty]
        have := h.two hl hr
        omega
      · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
        have := hv.base_two hs hl hr
        omega
    split <;> omega
  have he (r : Point) : chosenWeight S T r l = sectorWeight S r l := by
    have hz : sideFees S r l = ∅ := eq_empty_of_forall_notMem fun _ ha => hv (live_of_side ha)
    have ht : T r l = ∅ := eq_empty_of_forall_notMem fun _ ha =>
      hv (live_of_side (h.sub _ _ ha))
    simp only [chosenWeight,sectorWeight,ht,hz,card_empty,mul_zero]
  simp only [he]
  exact sector_weight hs hl

theorem weight_bound (hs : Spans S) :
    3 * (∑ r ∈ S, ∑ l ∈ frozenLines S r, (tripleBase S r l).card) +
    4 * (∑ r ∈ S, ∑ l ∈ frozenLines S r, (T r l).card) ≤ 8 * frozenCount S := by
  have hu := sum_le_sum (s := tripleLines S) fun _ hl => h.at_line hs hl
  rw [← mul_sum,← frozen_sum S (chosenWeight S T),← frozen_sum S (fun _ _ => 1)] at hu
  simpa only [chosenWeight,frozenCount,sum_add_distrib,← mul_sum,← card_eq_sum_ones] using hu

theorem credit (hs : Spans S) (hn : maxLine S + 4 < S.card) (U : Finset (Finset Point))
    (hh : ∀ ⦃A⦄, A ∈ U → A ∉ refunded S → 1 ≤ claimCount S T A) :
    3 * (pending S).card + 2 * U.card ≤ 4 * frozenCount S + 2 * (discarded S).card := by
  let V := U \ refunded S
  have h₁ := (sum_le_sum (s := pending S) fun _ ha => pending_claims hs hn ha).trans
    (sum_claims S (pending S) (tripleBase S))
  have h₂ := (sum_le_sum (s := V) fun _ ha =>
    hh (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2).trans (sum_claims S V T)
  rw [sum_const,smul_eq_mul] at h₁ h₂
  have hu := h.weight_bound hs
  have h₃ : V.card + (U ∩ refunded S).card = U.card := card_sdiff_add_card_inter _ _
  have h₄ : (U ∩ refunded S).card ≤ (discarded S).card :=
    (card_le_card inter_subset_right).trans card_image_le
  omega

theorem charged_witnessed (hs : Spans S) (hn : maxLine S + 4 < S.card) (U : Finset (Finset Point))
    (hh : ∀ ⦃A⦄, A ∈ U → A ∉ refunded S → 1 ≤ claimCount S T A) :
    ∃ c : ArrangementRuns S, c.Witnessed ∧ 2 * total c.system.pivots Pivot.charge +
      9 * ((pending S).card : ℤ) + 6 * (U.card : ℤ) ≤
      2 * (2 * (badCorners S : ℤ) + 6 * ((broken S 0).card : ℤ) + 4 * (exits S : ℤ) +
        6 * (freeSides S : ℤ) + 2 * (defects S : ℤ) - 8 * (mass S : ℤ)) := by
  obtain ⟨c,hv,hc⟩ := following_witnessed hs
  rw [← Nat.cast_sum] at hc
  have := following_total hs
  have := h.credit hs hn U hh
  exact ⟨c,hv,by omega⟩

theorem charged (hs : Spans S) (hn : maxLine S + 4 < S.card) (U : Finset (Finset Point))
    (hh : ∀ ⦃A⦄, A ∈ U → A ∉ refunded S → 1 ≤ claimCount S T A) :
    ∃ c : ArrangementRuns S, 2 * total c.system.pivots Pivot.charge +
      9 * ((pending S).card : ℤ) + 6 * (U.card : ℤ) ≤
      2 * (2 * (badCorners S : ℤ) + 6 * ((broken S 0).card : ℤ) + 4 * (exits S : ℤ) +
        6 * (freeSides S : ℤ) + 2 * (defects S : ℤ) - 8 * (mass S : ℤ)) := by
  obtain ⟨c,_,hc⟩ := h.charged_witnessed hs hn U hh
  exact ⟨c,hc⟩

end PaidTwice

theorem hot_credit (hs : Spans S) (hn : maxLine S + 6 < S.card) :
    ∃ c : ArrangementRuns S, 2 * total c.system.pivots Pivot.charge +
      9 * ((pending S).card : ℤ) + 6 * ((hotSide S).card : ℤ) ≤
      2 * (2 * (badCorners S : ℤ) + 6 * ((broken S 0).card : ℤ) + 4 * (exits S : ℤ) +
        6 * (freeSides S : ℤ) + 2 * (defects S : ℤ) - 8 * (mass S : ℤ)) := by
  have h : PaidTwice S (hotFees S) :=
    ⟨fun _ _ => filter_subset _ _,fun _ hl _ hx => hotFees_le hs hn hl hx⟩
  exact h.charged hs (by omega) (hotSide S) fun _ ha => hot_claim hs ha

end Orchard.Dual

#print axioms Orchard.Dual.PaidTwice.weight_bound
#print axioms Orchard.Dual.PaidTwice.credit
#print axioms Orchard.Dual.hot_credit
