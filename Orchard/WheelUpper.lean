import Orchard.DualRim
import Orchard.RefinedUpper
import Orchard.OpeningRuns

/-!
# A continuous maximum using the ordinary crossing obstruction

Nontriangular sides adjacent to bad triangles pay for those triangles.
The remaining surrounded failures cost at most four per ordinary
intersection and four per high incidence on the antipodal lift.
The opening credit and the empty intervals are counted on the
same runs.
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

theorem Dual.rim_sum (hs : Spans S) :
    ∑ p ∈ S, refinedLoadAt S p ≤ 2 * badCorners S +
      10 * (freeSides S + (broken S 0).card) := by
  have hh : ∑ p ∈ S, refinedLoadAt S p ≤
      2 * (cost S 0 + exits S) + (blockedRefined S).card :=
    bill_total (P := RefinedGate S) (T := blockedRefined S)
      (fun hf => refined_gate_of_open hs hf)
  have := blocked_by_count S (R := freeSides S) (enteringGood_sum _ _)
  have := exits_parts hs
  have := cost_eq hs 0
  omega

theorem Violates.wheel_charge (hv : Violates S) (hn : 8 ≤ S.card) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge + 776 +
      104 * ((linesOfSize S 4).card : ℤ) + 43 * (richCost S : ℤ) +
      96 * (lineExcess S : ℤ) + (if (S.card : ℤ) % 3 = 0 then 244 else 0) ≤
      122 * ((S.card : ℤ) - (highPoints S).card) := by
  have hs := hv.spans (by omega)
  obtain ⟨c,hc⟩ := opening_credit hs
  rw [← Nat.cast_sum] at hc
  have := rim_sum hs
  have := free_bound hs (line_slack hv hn)
  have := mass_split S
  have := mass_le S
  have := highPoints_bound S
  have := corner_bound hs
  have := hv.budget
  unfold defects at *
  exact ⟨c,by split_ifs at * <;> omega⟩

theorem upper_from_2240 (n : ℕ) (hn : 2240 ≤ n) : Upper n := by
  intro S hS
  subst n
  by_contra he
  have hv : Violates S := not_le.mp he
  obtain ⟨c,hc⟩ := hv.wheel_charge (by omega)
  exact he (c.system.clean_exact c.paths (by decide : (48 : ℤ) ≤ 122)
    (by omega) (by omega) (by split_ifs at hc <;> omega))

theorem maximum_from_2240 (n : ℕ) (hn : 2240 ≤ n) : Maximum n :=
  (maximum_iff_upper n (by omega)).mpr (upper_from_2240 n hn)

theorem least_le_2240 : leastThreshold ≤ 2240 := least_le maximum_from_2240

end Orchard

#print axioms Orchard.Dual.rim_sum
#print axioms Orchard.Violates.wheel_charge
#print axioms Orchard.upper_from_2240
#print axioms Orchard.maximum_from_2240
#print axioms Orchard.least_le_2240
