import research.translation.CConic
import research.translation.Phase7Recovery
import research.translation.Phase7Budgets

/-!
# Unconditional `SmallConics` Exclusion (Phase 7.2A)

Direct wrappers around `Chords.exclude` that drop `InRange S` and construct
`ArrangementRuns S` unconditionally from a quadratic or `23/15`-power defect
bound.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC

/-- Direct wrapper around `Chords.exclude` without any `InRange S` hypothesis. -/
theorem phase7_small_conics {S : Finset Point} {c : ArrangementRuns S}
    (hc : Input S c) (hn : 1000000000 ≤ S.card)
    (hd : 1000000000 * defects S ≤ S.card ^ 2) :
    SmallConics S :=
  fun _ hq => Chords.exclude hc hq hn hd

/-- Unconditional `SmallConics S` from `10^9 ≤ S.card` and
`10^9 * defects S ≤ S.card ^ 2`, constructing `ArrangementRuns S` internally. -/
theorem phase7_small_conics_unconditional {S : Finset Point}
    (hn : 1000000000 ≤ S.card)
    (hd : 1000000000 * defects S ≤ S.card ^ 2) :
    SmallConics S := by
  have hn30k : 30000 ≤ S.card := by omega
  have h60k : 60000 * defects S ≤ S.card ^ 2 := by
    have hmul : 60000 * defects S ≤ 1000000000 * defects S :=
      Nat.mul_le_mul_right _ (by decide)
    exact hmul.trans hd
  have hbud : 30000 * budget S ≤ S.card := size_of_small_ratio hn30k h60k
  have hb : 1 ≤ budget S := le_max_left _ _
  have hd' : defects S ≤ budget S * S.card :=
    (ceiling (by omega : 0 < S.card) hb).mp le_rfl
  obtain ⟨c, hc⟩ := input hb hd' hbud
  exact phase7_small_conics hc hn hd

/-- Unconditional `SmallConics S` from any `23/15`-power defect bound
`C * defects S ^ 15 ≤ S.card ^ 23` with `10^9 ≤ N` and `10^(9*15) ≤ C`. -/
theorem phase7_small_conics_of_power {S : Finset Point} {C N : ℕ}
    (hN : 1000000000 ≤ N) (hC : 1000000000 ^ 15 ≤ C)
    (hn : N ≤ S.card) (hD : C * defects S ^ 15 ≤ S.card ^ 23) :
    SmallConics S := by
  have hn' : 1000000000 ≤ S.card := hN.trans hn
  have hd : 1000000000 * defects S ≤ S.card ^ 2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 15 ≠ 0)).mp
    calc
      (1000000000 * defects S) ^ 15
          = 1000000000 ^ 15 * defects S ^ 15 := by ring
      _ ≤ C * defects S ^ 15 := Nat.mul_le_mul_right _ hC
      _ ≤ S.card ^ 23 := hD
      _ ≤ S.card ^ 30 := Nat.pow_le_pow_right (by omega : 0 < S.card) (by decide : 23 ≤ 30)
      _ = (S.card ^ 2) ^ 15 := by ring
  exact phase7_small_conics_unconditional hn' hd

/-- Endpoint instantiation of `phase7_small_conics_of_power` for
`Grid.N_actual` and `Grid.C_eps_actual`. -/
theorem phase7_small_conics_actual {S : Finset Point}
    (hn : Grid.N_actual ≤ S.card)
    (hD : Grid.C_eps_actual * defects S ^ 15 ≤ S.card ^ 23) :
    SmallConics S :=
  phase7_small_conics_of_power (by norm_num [Grid.N_actual])
    ((Nat.pow_le_pow_left (by decide : 1000000000 ≤ 1200000000) 15).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 10)))
    hn hD

#print axioms phase7_small_conics
#print axioms phase7_small_conics_unconditional
#print axioms phase7_small_conics_of_power
#print axioms phase7_small_conics_actual

end Orchard.RealRows.TheoremC
