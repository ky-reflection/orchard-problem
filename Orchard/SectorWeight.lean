import Orchard.LiveSectors

/-!
# Joint prices at all triple intersections

Base requests have weight three per endpoint, side requests have
weight two. If there is a good sector, each frozen direction has
weight at most eight by the disjointness of the two request types.
Otherwise the three frozen directions together have weight at most
twenty-four.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

variable {S : Finset Point} {r : Point} {l : Set Point}

def sectorWeight (S : Finset Point) (r : Point) (l : Set Point) : ℕ :=
  3 * (tripleBase S r l).card + 2 * (sideFees S r l).card

theorem live_weight (hs : Spans S) (hl : l ∈ tripleLines S) (hv : LiveVertex S l)
    (hr : r ∈ pointsOn S l) : sectorWeight S r l ≤ 8 := by
  unfold sectorWeight
  by_cases h : (sideFees S r l).Nonempty
  · obtain ⟨A,ha⟩ := h
    have he : tripleBase S r l = ∅ := eq_empty_of_forall_notMem fun _ hb =>
      fees_exclusive ha (mem_filter.mp hb).1
    rw [he,card_empty]
    have := sideFees_le hl hr
    omega
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    have := hv.base_two hs hl hr
    omega

theorem sector_weight (hs : Spans S) (hl : l ∈ tripleLines S) :
    (∑ r ∈ pointsOn S l, if Frozen S r l then sectorWeight S r l else 0) ≤
      8 * ∑ r ∈ pointsOn S l, if Frozen S r l then 1 else 0 := by
  by_cases h : LiveVertex S l
  · rw [mul_sum]
    apply sum_le_sum
    intro r hr
    have := live_weight hs hl h hr
    split <;> omega
  have hsides (r : Point) : sideFees S r l = ∅ :=
    eq_empty_of_forall_notMem fun _ ha => h (live_of_side ha)
  have h₁ : (∑ r ∈ pointsOn S l, if Frozen S r l then sectorWeight S r l else 0) =
      ∑ r ∈ pointsOn S l, 3 * (tripleBase S r l).card := by
    apply sum_congr rfl
    intro r hr
    rw [ite_eq_left (frozen_of_dead h hr),sectorWeight,hsides,card_empty,mul_zero,add_zero]
  have h₂ : (∑ r ∈ pointsOn S l, if Frozen S r l then 1 else (0 : ℕ)) = 3 := by
    rw [← sum_filter,← card_eq_sum_ones,filter_true_of_mem fun _ => frozen_of_dead h,
      (mem_tripleLines.mp hl).2]
  rw [h₁,h₂,← mul_sum]
  have := base_eight hs hl
  omega

theorem frozen_sum (S : Finset Point) (w : Point → Set Point → ℕ) :
    (∑ r ∈ S, ∑ l ∈ frozenLines S r, w r l) =
      ∑ l ∈ tripleLines S, ∑ r ∈ pointsOn S l, if Frozen S r l then w r l else 0 := by
  simp only [frozenLines,pointsOn,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro r _
  split_ifs <;> first | rfl | tauto

theorem total_weight (hs : Spans S) :
    3 * (∑ r ∈ S, ∑ l ∈ frozenLines S r, (tripleBase S r l).card) +
    2 * (∑ r ∈ S, ∑ l ∈ frozenLines S r, (sideFees S r l).card) ≤ 8 * frozenCount S := by
  have h := sum_le_sum (s := tripleLines S) fun _ hl => sector_weight hs hl
  rw [← mul_sum,← frozen_sum S (sectorWeight S),← frozen_sum S (fun _ _ => 1)] at h
  simpa only [sectorWeight,frozenCount,sum_add_distrib,← mul_sum,← card_eq_sum_ones] using h

end Orchard.Dual

#print axioms Orchard.Dual.sector_weight
#print axioms Orchard.Dual.total_weight
