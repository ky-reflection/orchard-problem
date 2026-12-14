import Orchard.GuardUpper
import Orchard.WholePrice

/-!
# Minimum-price splits for two strip allowances
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard
open RealRows (System highPoints)
open OrchardTail (Pivot)
open OrchardLosses (total)

variable {S : Finset Point}

theorem RealRows.System.price106 (c : System S) (hv : Violates S) (hc : c.Paths)
    (hn : 1553 ≤ S.card)
    (hb : total c.pivots Pivot.charge ≤ 106 * ((S.card : ℤ) - (highPoints S).card)) : False := by
  apply c.whole_price hv hc (by decide : (9 : ℤ) ≤ 13) (by omega) hb
  intro r hr hr'
  by_cases h : r < 96
  · exact ⟨11,by omega⟩
  by_cases h' : r < 104
  · exact ⟨12,by omega⟩
  exact ⟨13,by omega⟩

theorem RealRows.System.price102 (c : System S) (hv : Violates S) (hc : c.Paths)
    (hn : 1385 ≤ S.card)
    (hb : total c.pivots Pivot.charge ≤ 102 * ((S.card : ℤ) - (highPoints S).card)) : False := by
  apply c.whole_price hv hc (by decide : (9 : ℤ) ≤ 12) (by omega) hb
  intro r hr hr'
  by_cases h : r < 88
  · exact ⟨10,by omega⟩
  by_cases h' : r < 96
  · exact ⟨11,by omega⟩
  exact ⟨12,by omega⟩

theorem upper_from_1553 (n : ℕ) (hn : 1553 ≤ n) : Upper n := by
  intro S hS
  subst n
  by_contra he
  have hv : Violates S := not_le.mp he
  obtain ⟨c,hc⟩ := hv.guarded_charge (by omega)
  exact c.system.price106 hv c.paths hn (by split_ifs at hc <;> omega)

theorem maximum_from_1553 (n : ℕ) (hn : 1553 ≤ n) : Maximum n :=
  (maximum_iff_upper n (by omega)).mpr (upper_from_1553 n hn)

theorem least_le_1553 : leastThreshold ≤ 1553 := least_le maximum_from_1553

end Orchard

#print axioms Orchard.RealRows.System.price106
#print axioms Orchard.RealRows.System.price102
#print axioms Orchard.upper_from_1553
#print axioms Orchard.maximum_from_1553
#print axioms Orchard.least_le_1553
