import Orchard.CrossPopulation
import Orchard.CrossBill
import Orchard.CrossChecks

/-!
# The real orchard maximum from 875

The strip allowance is attained at several lengths. Keeping the full
defect count on both sides leaves an integer gap of eight at 875.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard
open RealRows
open OrchardLosses (total)
open OrchardTail (Pivot)

theorem reverse_gap {n H D J : ℤ} (hn : 875 ≤ n) (hh : 0 ≤ H) (hh' : H ≤ n)
    (hd : D ≤ n - 4) (hj : J + 288 + 90*H ≤ 90*D)
    (hp : 8 * ((n-H)*((n-1)*16)) + 1061*(2*D) ≤ 1277*J) : False := by
  have he := mul_nonneg (show 0 ≤ n-875 by omega) (show 0 ≤ n-H by omega)
  have hm : 8 ≤ n-H := by
    by_contra! h
    linarith
  have hb := mul_nonneg (show 0 ≤ n-875 by omega) (show 0 ≤ 128*(n-H)-936 by omega)
  linarith

theorem upper_from_875 (n : ℕ) (hn : 875 ≤ n) : Upper n := by
  by_cases h : 986 ≤ n
  · exact upper_from_986 n h
  intro S hS
  subst n
  by_contra he
  have hv : Violates S := not_le.mp he
  obtain ⟨c,hw,hc⟩ := hv.rim_charge (by omega)
  have hd : (defects S:ℤ) ≤ (S.card:ℤ) - 4 := by
    have := hv.budget
    split_ifs at * <;> omega
  have hl := c.line37 hv hn (by omega) (by omega)
  have hm := c.reverse_price (hv.spans (by omega)) (by omega) hw quote875_checks hl
    (fun _ hf hg => c.smooth101 hv (by omega) hl (by omega) hf hg)
  apply reverse_gap (n := S.card) (H := (highPoints S).card) (J := total c.system.pivots Pivot.charge)
    (by omega) (by omega) (Int.ofNat_le.mpr (card_le_card (highPoints_subset S))) hd (by omega)
  exact hm

theorem maximum_from_875 (n : ℕ) (hn : 875 ≤ n) : Maximum n :=
  (maximum_iff_upper n (by omega)).mpr (upper_from_875 n hn)

theorem least_le_875 : leastThreshold ≤ 875 := least_le maximum_from_875

end Orchard

#print axioms Orchard.reverse_gap
#print axioms Orchard.upper_from_875
#print axioms Orchard.maximum_from_875
#print axioms Orchard.least_le_875
