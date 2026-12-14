import Orchard.DefectHoles
import Orchard.Population

/-!
# Defect-aware prices at coefficient ninety

The upper bound on the population of a cubic first gives a
uniform bound on strip length. This forces a minimum clean charge,
which can then be fed back into the population bound. At the last
step the integer strip count and the mandatory omissions allow a
single inequality for the whole range.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.ArrangementRuns
open OrchardPlane (Form)
open OrchardTail (Pivot)
open OrchardLosses (total)

variable {S : Finset Point} {F : Form ℝ} {p : Point} (c : ArrangementRuns S)

theorem span96 (hv : Violates S) (hn : 985 ≤ S.card) (hn' : S.card < 1107)
    (hb : total c.system.pivots Pivot.charge + 648 ≤
      90 * ((S.card : ℤ) - (highPoints S).card))
    (hp : p ∈ S) (he : p ∉ highPoints S) :
    (S.card : ℤ) - 1 ≤ (c.system.pivot p).count * 96 + (c.system.pivot p).holes := by
  have hl : maxLine S ≤ 47 := by
    have := hv.maxLine_cap (by omega)
    by_contra! h
    have hm := Int.mul_le_mul_of_nonneg_right (show (48 : ℤ) ≤ (maxLine S : ℤ) by omega)
      (show (0 : ℤ) ≤ (maxLine S : ℤ) - 1 by omega)
    linarith
  have h₁ (F : Form ℝ) (hf : F.full) (hg : F.noLine) :
      ((zeroSet S F).card : ℤ) < 114 :=
    c.system.population_limit (A := 114) (m := 0) hv (by omega) hf hg (by decide)
      (by decide) (fun _ _ _ => c.system.charge_nonneg _) hb (by omega) (by omega)
  have hm (q : Point) (hq : q ∈ S) (heq : q ∉ highPoints S) :
      72 ≤ (c.system.pivot q).charge := by
    have hu := clean_span c (s := 110) (by omega) hq heq (by omega) (by
      intro F hf hg k hk
      have := h₁ F hf hg
      omega)
    have := (c.system.pivot q).holes_nn
    unfold Pivot.charge
    omega
  have h₂ (F : Form ℝ) (hf : F.full) (hg : F.noLine) :
      ((zeroSet S F).card : ℤ) < 103 :=
    c.system.population_limit (A := 103) (m := 72) hv (by omega) hf hg (by decide)
      (by decide) hm hb (by omega) (by omega)
  have hm' (q : Point) (hq : q ∈ S) (heq : q ∉ highPoints S) :
      84 ≤ (c.system.pivot q).charge := by
    have hu := clean_span c (s := 98) (by omega) hq heq (by omega) (by
      intro F hf hg k hk
      have := h₂ F hf hg
      omega)
    have := (c.system.pivot q).holes_nn
    unfold Pivot.charge
    omega
  apply clean_span c (by omega) hp he (by omega)
  intro F hf hg k hk
  have h₃ : ((zeroSet S F).card : ℤ) < 102 :=
    c.system.population_limit (A := 102) (m := 84) hv (by omega) hf hg (by decide)
      (by decide) hm' hb (by omega) (by omega)
  by_contra! h
  have hu := c.system.rounded_price hf hg (by decide : (0 : ℤ) ≤ 84)
    (by decide) hm' hb
  rw [show (8 * ((zeroSet S F).card : ℤ) + 8)/9 = 90 by omega] at hu
  have := zero_add_off S F
  omega

theorem price986 (hv : Violates S) (hn : 986 ≤ S.card) (hn' : S.card < 1107)
    (hb : total c.system.pivots Pivot.charge + 648 + 90 * ((highPoints S).card : ℤ) +
      90 * ((S.card : ℤ) - 4 - (defects S : ℤ)) ≤ 90 * (S.card : ℤ)) : False := by
  have hd : (defects S : ℤ) ≤ (S.card : ℤ) - 4 := by
    have := hv.budget
    split_ifs at * <;> omega
  have hh : total c.system.pivots Pivot.charge + 648 ≤
      90 * ((S.card : ℤ) - (highPoints S).card) := by omega
  by_cases he : S.card ≤ 1003
  · have hu := c.degree_charge (a := 2200) (b := 17) (d := 25) (by decide) (by decide) (by
      intro p hp hg
      have := c.span96 hv (by omega) hn' hh hp hg
      have := c.degree_le_holes hp
      unfold Pivot.charge
      omega)
    omega
  have hu := c.degree_charge (a := 2464) (b := 20) (d := 28) (by decide) (by decide) (by
    intro p hp hg
    have := c.span96 hv (by omega) hn' hh hp hg
    have := c.degree_le_holes hp
    unfold Pivot.charge
    omega)
  omega

end Orchard.RealRows.ArrangementRuns

#print axioms Orchard.RealRows.ArrangementRuns.span96
#print axioms Orchard.RealRows.ArrangementRuns.price986
