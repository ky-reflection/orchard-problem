import Orchard.DualPending
import Orchard.WholeUpper

/-!
# The real maximum from 1,385

The frozen-column and directional estimates use one set of
actual runs. The resulting allowance has coefficient 102 and
retains separate terms for high vertices and the residue.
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

theorem Violates.pending_charge (hv : Violates S) (hn : 8 ≤ S.card) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge +
      2 * ((discarded S).card : ℤ) + 696 + 25 * (richCost S : ℤ) +
      48 * (lineExcess S : ℤ) + (if (S.card : ℤ) % 3 = 0 then 204 else 0) ≤
      102 * ((S.card : ℤ) - (highPoints S).card) := by
  have hs := hv.spans (by omega)
  have hl := line_slack hv hn
  obtain ⟨c,hc⟩ := guarded_credit hs hl
  rw [← Nat.cast_sum] at hc
  have := pending_sum hs hl
  have := high_excess S
  have := mass_split S
  have := mass_le S
  have := highPoints_bound S
  have := corner_bound hs
  have := hv.budget
  unfold defects at *
  exact ⟨c,by split_ifs at * <;> omega⟩

theorem upper_from_1385 (n : ℕ) (hn : 1385 ≤ n) : Upper n := by
  intro S hS
  subst n
  by_contra he
  have hv : Violates S := not_le.mp he
  obtain ⟨c,hc⟩ := hv.pending_charge (by omega)
  exact c.system.price102 hv c.paths hn (by split_ifs at hc <;> omega)

theorem maximum_from_1385 (n : ℕ) (hn : 1385 ≤ n) : Maximum n :=
  (maximum_iff_upper n (by omega)).mpr (upper_from_1385 n hn)

theorem least_le_1385 : leastThreshold ≤ 1385 := least_le maximum_from_1385

end Orchard

#print axioms Orchard.Violates.pending_charge
#print axioms Orchard.upper_from_1385
#print axioms Orchard.maximum_from_1385
#print axioms Orchard.least_le_1385
