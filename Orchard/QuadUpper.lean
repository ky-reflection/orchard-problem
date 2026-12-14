import Orchard.DualBankJoint
import Orchard.RowUpper
import Orchard.QuadCredit

/-!
# Quadrilateral savings and the maximum from 1,107

Pair the ordinary-square account with a single choice of strips.
The extra cost of longer faces is absorbed by their Euler excess.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard
open Orchard.Dual
open RealRows (System ArrangementRuns highPoints highPoints_bound clean_span)
open OrchardLosses (total)
open OrchardTail (Pivot)
open OrchardPlane (Form)

variable {S : Finset Point} {F : Form ℝ}

theorem Violates.quad_charge (hv : Violates S) (hn : 12 ≤ S.card) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge +
      664 + 23 * (richCost S : ℤ) + 8 * (lineExcess S : ℤ) +
      (if (S.card : ℤ) % 3 = 0 then 188 else 0) ≤
      94 * ((S.card : ℤ) - (highPoints S).card) := by
  have hs := hv.spans (by omega)
  have hl := six_slack hv hn
  obtain ⟨c,hc⟩ := quad_credit hs hl
  have := bank_joint hs (by omega)
  have := free_with_broken hs
  have := high_excess S
  have := mass_split S
  have := mass_le S
  have := highPoints_bound S
  have := wide_bound hs
  have := hv.budget
  unfold defects at *
  exact ⟨c,by split_ifs at * <;> omega⟩

theorem RealRows.System.population94 (c : System S) (hv : Violates S) (hn : 1107 ≤ S.card)
    (hf : F.full) (hl : F.noLine)
    (hg : ∀ p ∈ S, p ∉ highPoints S → 88 ≤ (c.pivot p).charge)
    (hb : total c.pivots Pivot.charge + 664 ≤ 94 * ((S.card : ℤ) - (highPoints S).card)) :
    (zeroSet S F).card ≤ 104 := by
  have ha := c.population_limit (A := 106) hv (by omega) hf hl (by decide) (by decide) hg hb
    (by omega) (by omega)
  by_contra! hh
  have hu := c.rounded_price hf hl (by decide) (by decide) hg hb
  rw [show (8 * ((zeroSet S F).card : ℤ) + 8)/9 = 94 by omega] at hu
  have := zero_add_off S F
  omega

theorem RealRows.ArrangementRuns.price1107 (c : ArrangementRuns S) (hv : Violates S)
    (hn : 1107 ≤ S.card) (hn' : S.card < 1147)
    (hb : total c.system.pivots Pivot.charge + 664 ≤ 94 * ((S.card : ℤ) - (highPoints S).card)) :
    False := by
  have hc : total c.system.pivots Pivot.charge < 94 * ((S.card : ℤ) - (highPoints S).card) := by
    omega
  obtain ⟨p,hp,he,hC,hmin⟩ := c.system.min_clean hv hc.le
  have hlt := c.system.price_strict hc hmin
  have hm := c.system.charge_nonneg p
  by_cases h : (c.system.pivot p).charge < 80
  · exact c.system.whole_step hv c.paths (by decide : (9 : ℤ) ≤ 9) (by omega) (by omega)
      hm hp he (le_refl _) (by omega) hC hmin hc.le
  by_cases h' : (c.system.pivot p).charge < 88
  · exact c.system.whole_step hv c.paths (by decide : (9 : ℤ) ≤ 10) (by omega) (by omega)
      hm hp he (le_refl _) (by omega) hC hmin hc.le
  have hl : maxLine S ≤ 48 := by
    have := hv.maxLine_cap (by omega)
    by_contra! h
    have hm := Int.mul_le_mul_of_nonneg_right (show (49 : ℤ) ≤ (maxLine S : ℤ) by omega)
      (show (0 : ℤ) ≤ (maxLine S : ℤ) - 1 by omega)
    linarith
  have hu := clean_span c (s := 100) (by omega) hp he (by omega) (by
    intro F hf hg k hk
    have := c.system.population94 hv hn hf hg (fun q hq hd => (not_lt.mp h').trans (hmin q hq hd)) hb
    omega)
  have hh' := (c.system.pivot p).holes_nn
  unfold Pivot.charge at *
  omega

theorem upper_from_1107 (n : ℕ) (hn : 1107 ≤ n) : Upper n := by
  by_cases h : 1147 ≤ n
  · exact upper_from_1147 n h
  intro S hS
  subst n
  by_contra he
  have hv : Violates S := not_le.mp he
  obtain ⟨c,hc⟩ := hv.quad_charge (by omega)
  exact c.price1107 hv hn (by omega) (by split_ifs at hc <;> omega)

theorem maximum_from_1107 (n : ℕ) (hn : 1107 ≤ n) : Maximum n :=
  (maximum_iff_upper n (by omega)).mpr (upper_from_1107 n hn)

theorem least_le_1107 : leastThreshold ≤ 1107 := least_le maximum_from_1107

end Orchard

#print axioms Orchard.Violates.quad_charge
#print axioms Orchard.RealRows.System.population94
#print axioms Orchard.RealRows.ArrangementRuns.price1107
#print axioms Orchard.upper_from_1107
#print axioms Orchard.maximum_from_1107
#print axioms Orchard.least_le_1107
