import Orchard.GateBill
import Orchard.CreditRuns
import Orchard.CleanUpper

/-!
# Only charge entries from good chambers

Every exceptional direction already accounts for an interval
of the cut sweep with no triple partners to cover.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard
open Orchard.Dual
open RealRows (Run System ArrangementRuns highPoints highPoints_bound)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S : Finset Point} {p : Point}


theorem refined_sum (hs : Spans S) :
    ∑ p ∈ S, refinedLoadAt S p ≤ 12 * badCorners S + 10 * (broken S 0).card :=
  refined_total (P := RefinedGate S) hs (fun hf => refined_gate_of_open hs hf)

theorem Violates.refined_charge (hv : Violates S) (hn : 4 ≤ S.card) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge + 936 ≤
      170 * ((S.card : ℤ) - (highPoints S).card) := by
  have hs := hv.spans hn
  obtain ⟨c,hc⟩ := refined_credit hs
  rw [← Nat.cast_sum] at hc
  have := refined_sum hs
  have := broken_mass S
  have := mass_le S
  have := highPoints_bound S
  have := corner_bound hs
  have := hv.budget
  unfold defects at *
  exact ⟨c,by omega⟩

theorem upper_from_4265 (n : ℕ) (hn : 4265 ≤ n) : Upper n := by
  intro S hS
  subst n
  by_contra he
  have hv : Violates S := not_le.mp he
  obtain ⟨c,hc⟩ := hv.refined_charge (by omega)
  exact he (c.system.clean_exact c.paths (by decide : (48 : ℤ) ≤ 170) (by omega) (by omega) (by omega))

theorem maximum_from_4265 (n : ℕ) (hn : 4265 ≤ n) : Maximum n :=
  (maximum_iff_upper n (by omega)).mpr (upper_from_4265 n hn)

theorem least_le_4265 : leastThreshold ≤ 4265 := least_le maximum_from_4265

end Orchard

#print axioms Orchard.refined_sum
#print axioms Orchard.Violates.refined_charge
#print axioms Orchard.upper_from_4265
#print axioms Orchard.maximum_from_4265
#print axioms Orchard.least_le_4265
