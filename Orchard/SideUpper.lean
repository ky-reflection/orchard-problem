import Orchard.DualJoint
import Orchard.PendingUpper
import Orchard.TripleCredit

/-!
# Joint charges and a strict integer price bound

The constant saving in the total removes the twelve-strip case
even though the resulting coefficient is exactly 96.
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


theorem Violates.side_charge (hv : Violates S) (hn : 8 ≤ S.card) :
    ∃ c : ArrangementRuns S, 2 * total c.system.pivots Pivot.charge +
      3 * ((pending S).card : ℤ) + (discarded S).card +
      1344 + 46 * (richCost S : ℤ) + 72 * (lineExcess S : ℤ) +
      (if (S.card : ℤ) % 3 = 0 then 384 else 0) ≤
      192 * ((S.card : ℤ) - (highPoints S).card) := by
  have hs := hv.spans (by omega)
  have hl := line_slack hv hn
  obtain ⟨c,hc⟩ := triple_credit hs hl
  have := joint_price hs hl
  have := free_with_broken hs
  have := high_excess S
  have := mass_split S
  have := mass_le S
  have := highPoints_bound S
  have := corner_bound hs
  have := hv.budget
  unfold defects at *
  exact ⟨c,by split_ifs at * <;> omega⟩


namespace RealRows.System

variable (c : System S)

theorem price_strict {C : ℤ} {p : Point}
    (hb : total c.pivots Pivot.charge < C * ((S.card : ℤ) - (highPoints S).card))
    (hmin : ∀ q ∈ S, q ∉ highPoints S → (c.pivot p).charge ≤ (c.pivot q).charge) :
    (c.pivot p).charge < C := by
  by_contra! h
  have hs : ∑ _p ∈ S \ highPoints S, C ≤ ∑ p ∈ S \ highPoints S, (c.pivot p).charge := by
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq,hh⟩ := mem_sdiff.mp hq
    exact h.trans (hmin q hq hh)
  have ht := hs.trans_lt ((c.subset_charge sdiff_subset).trans_lt hb)
  rw [sum_const,nsmul_eq_mul,← clean_count,mul_comm _ C] at ht
  exact lt_irrefl _ ht

theorem price96 (hv : Violates S) (hc : c.Paths)
    (hn : 1198 ≤ S.card)
    (hb : total c.pivots Pivot.charge < 96 * ((S.card : ℤ) - (highPoints S).card)) : False := by
  obtain ⟨p,hp,hh,hc',hmin⟩ := c.min_clean hv hb.le
  have hr := c.price_strict hb hmin
  have hm := c.charge_nonneg p
  by_cases h : (c.pivot p).charge < 80
  · exact c.whole_step hv hc (by decide : (9 : ℤ) ≤ 9) (by omega) (by omega)
      hm hp hh (le_refl _) (by omega) hc' hmin hb.le
  by_cases h' : (c.pivot p).charge < 88
  · exact c.whole_step hv hc (by decide : (9 : ℤ) ≤ 10) (by omega) (by omega)
      hm hp hh (le_refl _) (by omega) hc' hmin hb.le
  exact c.whole_step hv hc (by decide : (9 : ℤ) ≤ 11) (by omega) (by omega)
    hm hp hh (le_refl _) (by omega) hc' hmin hb.le

end RealRows.System

theorem upper_from_1198 (n : ℕ) (hn : 1198 ≤ n) : Upper n := by
  intro S hS
  subst n
  by_contra he
  have hv : Violates S := not_le.mp he
  obtain ⟨c,hc⟩ := hv.side_charge (by omega)
  exact c.system.price96 hv c.paths hn (by split_ifs at hc <;> omega)

theorem maximum_from_1198 (n : ℕ) (hn : 1198 ≤ n) : Maximum n :=
  (maximum_iff_upper n (by omega)).mpr (upper_from_1198 n hn)

theorem least_le_1198 : leastThreshold ≤ 1198 := least_le maximum_from_1198

end Orchard

#print axioms Orchard.Violates.side_charge
#print axioms Orchard.RealRows.System.price_strict
#print axioms Orchard.RealRows.System.price96
#print axioms Orchard.upper_from_1198
#print axioms Orchard.maximum_from_1198
#print axioms Orchard.least_le_1198
