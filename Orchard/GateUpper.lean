import Orchard.DualLoad
import Orchard.BestGate
import Orchard.CleanUpper

/-!
# A continuous real maximum from 6,938

Test only the turns used for propagation. The sum over directed
failures pays for the number of gaps cut in the selected orientation.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard
open Orchard.Dual
open RealRows (Run System ArrangementRuns highPoints highPoints_bound assemble_runs)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S : Finset Point} {p : Point}

theorem gate_runs (hs : Spans S) (hp : p ∈ S) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card ≤
        8*(loadAt S p / 8 + 1) + defectDegree S p := by
  obtain ⟨w,hw⟩ := best_gate hp
  obtain ⟨L,hL,hcost⟩ := w.strips_gate hs hp
  unfold loadAt
  exact ⟨L,hL,by omega⟩

theorem load_charge {b : Point → ℕ}
    (hr : ∀ p ∈ S, ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card ≤
        8*(b p / 8 + 1) + defectDegree S p) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge ≤
      (∑ p ∈ S, (b p : ℤ)) + 8 * (S.card : ℤ) + 2 * (defects S : ℤ) := by
  obtain ⟨c,hc⟩ := assemble_runs (B := fun p => b p / 8) hr
  have hh : 8 * (∑ p ∈ S, ((b p / 8 : ℕ) : ℤ)) ≤ ∑ p ∈ S, (b p : ℤ) := by
    rw [mul_sum]
    exact sum_le_sum fun p _ => by omega
  exact ⟨c,by omega⟩

theorem Violates.gate_charge (hv : Violates S) (hn : 4 ≤ S.card) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge ≤
      218 * ((S.card : ℤ) - (highPoints S).card) := by
  have hs := hv.spans hn
  obtain ⟨c,hc⟩ := load_charge (b := loadAt S) fun _ => gate_runs hs
  rw [← Nat.cast_sum] at hc
  have := load_sum hs
  have := cost_eq hs 0
  have := broken_mass S
  have := mass_le S
  have := highPoints_bound S
  have := corner_bound hs
  have := hv.budget
  unfold defects at *
  exact ⟨c,by omega⟩

theorem upper_from_6938 (n : ℕ) (hn : 6938 ≤ n) : Upper n := by
  intro S hS
  subst n
  by_contra he
  have hv : Violates S := not_le.mp he
  obtain ⟨c,hc⟩ := hv.gate_charge (by omega)
  exact he (c.system.clean_exact c.paths (by decide : (48 : ℤ) ≤ 218) (by omega) (by omega) hc)

theorem maximum_from_6938 (n : ℕ) (hn : 6938 ≤ n) : Maximum n :=
  (maximum_iff_upper n (by omega)).mpr (upper_from_6938 n hn)

theorem least_le_6938 : leastThreshold ≤ 6938 := least_le maximum_from_6938

end Orchard

#print axioms Orchard.gate_runs
#print axioms Orchard.load_charge
#print axioms Orchard.Violates.gate_charge
#print axioms Orchard.upper_from_6938
#print axioms Orchard.maximum_from_6938
#print axioms Orchard.least_le_6938
