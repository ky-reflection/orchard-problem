import Orchard.DualFrontier
import Orchard.SweepQuarter
import Orchard.CleanTail
import Orchard.Threshold

/-!
# The real maximum from 79,109

Use a cheaper side of each sweep, pay high vertices by their actual
incidences, and count only exits from the first layer. The resulting
allowance is proportional to the number of points off all high lines.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard
open Orchard.Dual
open RealRows (Run System ArrangementRuns highPoints gapCost partition_runs assemble_runs)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S : Finset Point} {p : Point}

theorem quarter_runs (hs : Spans S) (hp : p ∈ S) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card ≤
        8*(errors S 3 p / 4 + 1) + defectDegree S p := by
  obtain ⟨w,hw⟩ := quarter_sweep hp 3
  obtain ⟨L,hL,hcost⟩ := partition_runs (E := fun i => Patch S (w.A i) 3)
    hp (w.small_block hp) w.all_blocks fun _ _ => w.run hs
  exact ⟨L,hL,by omega⟩

theorem quarter_charge (hs : Spans S) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge ≤
      2 * (cost S 3 : ℤ) + 8 * (S.card : ℤ) + 2 * (defects S : ℤ) := by
  obtain ⟨c,hc⟩ := assemble_runs (B := fun p => errors S 3 p / 4) fun _ hp => quarter_runs hs hp
  rw [← Nat.cast_sum] at hc
  have := quarter_total S 3
  exact ⟨c,by omega⟩

theorem Violates.clean_charge (hv : Violates S) (hn : 4 ≤ S.card) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge ≤
      746 * ((S.card : ℤ) - (highPoints S).card) := by
  have hs := hv.spans hn
  obtain ⟨c,hc⟩ := quarter_charge hs
  have := refined_three hs
  have := hv.budget
  exact ⟨c,by omega⟩

theorem upper_from_79109 (n : ℕ) (hn : 79109 ≤ n) : Upper n := by
  intro S hS
  subst n
  by_contra he
  have hv : Violates S := not_le.mp he
  obtain ⟨c,hc⟩ := hv.clean_charge (by omega)
  exact he (c.system.clean_exact c.paths (by decide : (48 : ℤ) ≤ 746) (by omega) (by omega) hc)

theorem maximum_from_79109 (n : ℕ) (hn : 79109 ≤ n) : Maximum n :=
  (maximum_iff_upper n (by omega)).mpr (upper_from_79109 n hn)

theorem least_le_79109 : leastThreshold ≤ 79109 := least_le maximum_from_79109

end Orchard

#print axioms Orchard.quarter_charge
#print axioms Orchard.Violates.clean_charge
#print axioms Orchard.upper_from_79109
#print axioms Orchard.maximum_from_79109
#print axioms Orchard.least_le_79109
