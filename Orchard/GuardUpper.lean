import Orchard.DualFlanked
import Orchard.WheelUpper

/-!
# The continuous range from 1,710

A broken triangle guarded on both sides of its ordinary corner
can have an exit only if it is surrounded. Using the same
ordinary crossing for these two counts improves the allowance.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard
open Orchard.Dual
open RealRows (ArrangementRuns highPoints highPoints_bound)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S : Finset Point}

namespace Dual

theorem exit_credit (hs : Spans S) : exits S + (guarded S).card ≤
    freeSides S + (broken S 0).card + (innerBad S).card := by
  have he : (failed S 0).filter (fun A => ¬ Tri S A) = nontriangles S := by
    ext A
    simp only [failed,nontriangles,mem_filter]
    constructor
    · rintro ⟨⟨ha,_⟩,hn⟩
      have h := hs.sides ha
      exact ⟨ha,by_contra fun hc => hn ⟨ha,by omega⟩⟩
    · rintro ⟨ha,h⟩
      have hn : ¬ Tri S A := fun ht => by have := ht.2; omega
      exact ⟨⟨ha,fun h => hn h.tri⟩,hn⟩
  have ht := sum_filter_add_sum_filter_not (failed S 0) (Tri S)
    (fun A => (forward S A 0).card)
  rw [he] at ht
  have hu : (∑ A ∈ broken S 0, (forward S A 0).card) + (guarded S).card ≤
      (broken S 0).card + (innerBad S).card := by
    have hq : ((broken S 0).filter fun A => A ∈ guarded S) = guarded S := by
      rw [filter_mem_eq_inter,inter_eq_right.mpr (guarded_subset S)]
    conv => lhs; rhs; rw [← hq,card_eq_sum_ones,sum_filter]
    conv => rhs; lhs; rw [card_eq_sum_ones]
    conv => rhs; rhs; rw [innerBad,card_eq_sum_ones,sum_filter]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro A ha
    have hh := one_exit ha
    by_cases hg : A ∈ guarded S
    · by_cases hn : (forward S A 0).Nonempty
      · rw [ite_eq_left hg,ite_eq_left (guarded_exit hg hn)]
        omega
      rw [not_nonempty_iff_eq_empty.mp hn,card_empty,ite_eq_left hg]
      omega
    rw [ite_eq_right hg]
    omega
  unfold exits freeSides broken at *
  omega

theorem guarded_sum (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    ∑ p ∈ S, refinedLoadAt S p ≤
      12 * badCorners S + 24 * (ordinaryLines S).card + 56 * highMass S := by
  have hh : ∑ p ∈ S, refinedLoadAt S p ≤
      2 * (cost S 0 + exits S) + (blockedRefined S).card :=
    bill_total (P := RefinedGate S) (T := blockedRefined S)
      (fun hf => refined_gate_of_open hs hf)
  have := blocked_by_count S (R := freeSides S) (enteringGood_sum _ _)
  have := exit_credit hs
  have := cost_eq hs 0
  have := free_with_broken hs
  have := guarded_weight hs hn
  omega

end Dual

theorem Violates.guarded_charge (hv : Violates S) (hn : 8 ≤ S.card) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge + 712 +
      8 * ((linesOfSize S 4).card : ℤ) + 27 * (richCost S : ℤ) +
      96 * (lineExcess S : ℤ) + (if (S.card : ℤ) % 3 = 0 then 212 else 0) ≤
      106 * ((S.card : ℤ) - (highPoints S).card) := by
  have hs := hv.spans (by omega)
  obtain ⟨c,hc⟩ := opening_credit hs
  rw [← Nat.cast_sum] at hc
  have := guarded_sum hs (line_slack hv hn)
  have := mass_split S
  have := mass_le S
  have := highPoints_bound S
  have := corner_bound hs
  have := hv.budget
  unfold defects at *
  exact ⟨c,by split_ifs at * <;> omega⟩

theorem upper_from_1710 (n : ℕ) (hn : 1710 ≤ n) : Upper n := by
  intro S hS
  subst n
  by_contra he
  have hv : Violates S := not_le.mp he
  obtain ⟨c,hc⟩ := hv.guarded_charge (by omega)
  exact he (c.system.clean_exact c.paths (by decide : (48 : ℤ) ≤ 106)
    (by omega) (by omega) (by split_ifs at hc <;> omega))

theorem maximum_from_1710 (n : ℕ) (hn : 1710 ≤ n) : Maximum n :=
  (maximum_iff_upper n (by omega)).mpr (upper_from_1710 n hn)

theorem least_le_1710 : leastThreshold ≤ 1710 := least_le maximum_from_1710

end Orchard

#print axioms Orchard.Dual.exit_credit
#print axioms Orchard.Dual.guarded_sum
#print axioms Orchard.Violates.guarded_charge
#print axioms Orchard.upper_from_1710
#print axioms Orchard.maximum_from_1710
#print axioms Orchard.least_le_1710
