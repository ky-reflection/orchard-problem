import Orchard.SideUpper
import Orchard.RichSpan
import Orchard.Population

/-!
# Three additional smooth points and the maximum from 1,147
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard
open RealRows (System ArrangementRuns highPoints clean_span)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S : Finset Point}

theorem RealRows.ArrangementRuns.price1147 (c : ArrangementRuns S) (hv : Violates S)
    (hn : 1147 ≤ S.card)
    (hb : total c.system.pivots Pivot.charge + 672 ≤ 96 * ((S.card : ℤ) - (highPoints S).card)) :
    False := by
  have hc : total c.system.pivots Pivot.charge < 96 * ((S.card : ℤ) - (highPoints S).card) := by
    omega
  by_cases hh : 1198 ≤ S.card
  · exact c.system.price96 hv c.paths hh hc
  have hL := hv.maxLine_cap (by omega)
  have hl : maxLine S ≤ 49 := by
    by_contra! h
    have hm := Int.mul_le_mul_of_nonneg_right (show (50 : ℤ) ≤ (maxLine S : ℤ) by omega)
      (show (0 : ℤ) ≤ (maxLine S : ℤ) - 1 by omega)
    linarith
  obtain ⟨p,hp,he,hC,hmin⟩ := c.system.min_clean hv hc.le
  have hlt := c.system.price_strict hc hmin
  have hm := c.system.charge_nonneg p
  by_cases h : (c.system.pivot p).charge < 80
  · exact c.system.whole_step hv c.paths (by decide : (9 : ℤ) ≤ 9) (by omega) (by omega)
      hm hp he (le_refl _) (by omega) hC hmin hc.le
  by_cases h' : (c.system.pivot p).charge < 88
  · exact c.system.whole_step hv c.paths (by decide : (9 : ℤ) ≤ 10) (by omega) (by omega)
      hm hp he (le_refl _) (by omega) hC hmin hc.le
  have hh' := (c.system.pivot p).holes_nn
  have hc' := fun F hf hg =>
    c.system.population96 hv hn (F := F) hf hg (not_lt.mp h') hC hmin hb
  by_cases hr : 90 ≤ (c.system.pivot p).charge
  · have hu := clean_span c (s := 102) (by omega) hp he (by omega) (by
      intro F hf hg k hk
      have := (hc' F hf hg).2 hr
      omega)
    unfold Pivot.charge at *
    omega
  have hu := clean_span c (s := 104) (by omega) hp he (by omega) (by
    intro F hf hg k hk
    have := (hc' F hf hg).1
    omega)
  unfold Pivot.charge at *
  omega

theorem upper_from_1147 (n : ℕ) (hn : 1147 ≤ n) : Upper n := by
  intro S hS
  subst n
  by_contra he
  have hv : Violates S := not_le.mp he
  obtain ⟨c,hc⟩ := hv.side_charge (by omega)
  exact c.price1147 hv hn (by split_ifs at hc <;> omega)

theorem maximum_from_1147 (n : ℕ) (hn : 1147 ≤ n) : Maximum n :=
  (maximum_iff_upper n (by omega)).mpr (upper_from_1147 n hn)

theorem least_le_1147 : leastThreshold ≤ 1147 := least_le maximum_from_1147

end Orchard

#print axioms Orchard.RealRows.ArrangementRuns.price1147
#print axioms Orchard.upper_from_1147
#print axioms Orchard.maximum_from_1147
#print axioms Orchard.least_le_1147
