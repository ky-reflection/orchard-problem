import Orchard.DualRimJoint
import Orchard.DegreePrice
import Orchard.QuadUpper

/-!
# The real orchard maximum from 986

The estimate retains the pair deficit until it is paired with
the total degree of all the missing partners.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard
open Orchard.Dual
open RealRows (ArrangementRuns highPoints highPoints_bound)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S : Finset Point}

theorem Violates.rim_charge (hv : Violates S) (hn : 12 ≤ S.card) :
    ∃ c : ArrangementRuns S, c.Witnessed ∧ total c.system.pivots Pivot.charge +
      288 + 90 * ((highPoints S).card : ℤ) + 22 * (richCost S : ℤ) +
      3 * ((wideBank S).card : ℤ) + 8 * ((multiple S).card : ℤ) ≤ 90 * (defects S : ℤ) := by
  have hs := hv.spans (by omega)
  have hl := six_slack hv hn
  obtain ⟨c,hw,hc⟩ := regular_credit hs hl
  have := rim_joint hs (by omega)
  have := free_multiple hs
  have := high_excess S
  have := mass_split S
  have := mass_le S
  have := highPoints_bound S
  have := wide_bound hs
  unfold defects at *
  exact ⟨c,hw,by omega⟩

theorem upper_from_986 (n : ℕ) (hn : 986 ≤ n) : Upper n := by
  by_cases h : 1107 ≤ n
  · exact upper_from_1107 n h
  intro S hS
  subst n
  by_contra he
  have hv : Violates S := not_le.mp he
  obtain ⟨c,_,hc⟩ := hv.rim_charge (by omega)
  exact c.price986 hv hn (by omega) (by omega)

theorem maximum_from_986 (n : ℕ) (hn : 986 ≤ n) : Maximum n :=
  (maximum_iff_upper n (by omega)).mpr (upper_from_986 n hn)

theorem least_le_986 : leastThreshold ≤ 986 := least_le maximum_from_986

end Orchard

#print axioms Orchard.Violates.rim_charge
#print axioms Orchard.upper_from_986
#print axioms Orchard.maximum_from_986
#print axioms Orchard.least_le_986
