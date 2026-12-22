import Orchard.RimUpper

/-!
# The population and line caps for size-sensitive strip pricing

A bound on all supports implies a lower bound on the minimum clean
charge. Two iterations also restrict the maximum size of a line.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows.ArrangementRuns

open OrchardPlane (Form)
open OrchardTail (Pivot)
open OrchardLosses (total)

variable {S : Finset Point} (c : ArrangementRuns S)

theorem range103 (hv : Violates S) (hn : 790 ≤ S.card) (hu : S.card < 875)
    (hb : total c.system.pivots Pivot.charge + 648 + 22 * (richCost S : ℤ) ≤
      90 * ((S.card : ℤ) - (highPoints S).card)) :
    maxLine S ≤ 32 ∧ ∀ F : Form ℝ, F.full → F.noLine → (smoothSet S F).card ≤ 103 := by
  have hh : total c.system.pivots Pivot.charge + 648 ≤
      90 * ((S.card : ℤ) - (highPoints S).card) := by omega
  have hl : maxLine S ≤ 47 := by
    have := hv.maxLine_cap (by omega)
    by_contra! h
    have hm := Int.mul_le_mul_of_nonneg_right (show (48 : ℤ) ≤ (maxLine S : ℤ) by omega)
      (show (0 : ℤ) ≤ (maxLine S : ℤ) - 1 by omega)
    linarith
  have h₀ (q : Point) (_ : q ∈ S) (_ : q ∉ highPoints S) := c.system.charge_nonneg q
  have h₁ (q : Point) (hq : q ∈ S) (he : q ∉ highPoints S) :
      56 ≤ (c.system.pivot q).charge := by
    have := clean_span c (s := 114) (by omega) hq he (by omega) (by
      intro G hg hi k hk
      have := c.system.population_limit (A := 118) hv (by omega) hg hi (by decide)
        (by decide) h₀ hh (by omega) (by omega)
      omega)
    have := (c.system.pivot q).holes_nn
    unfold Pivot.charge
    omega
  have h₂ (q : Point) (hq : q ∈ S) (he : q ∉ highPoints S) :
      64 ≤ (c.system.pivot q).charge := by
    have := clean_span c (s := 102) (by omega) hq he (by omega) (by
      intro G hg hi k hk
      have := c.system.population_limit (A := 107) hv (by omega) hg hi (by decide)
        (by decide) h₁ hh (by omega) (by omega)
      omega)
    have := (c.system.pivot q).holes_nn
    unfold Pivot.charge
    omega
  constructor
  · by_contra! h
    have := rich_line_cost S (by omega)
    have he := Int.mul_le_mul_of_nonneg_right (show (33:ℤ) ≤ (maxLine S : ℤ) by omega)
      (show 0 ≤ (maxLine S : ℤ)-1 by omega)
    have hx : 528 ≤ (richCost S : ℤ) := by linarith
    have ht : total c.system.pivots Pivot.charge ≤
        76 * ((S.card : ℤ) - (highPoints S).card) := by omega
    obtain ⟨p,hp,hp',hc,hm⟩ := c.system.min_clean hv ht
    exact c.system.whole_step hv c.paths (by decide : (9:ℤ) ≤ 9) (by omega)
      (by omega) (by decide : (0:ℤ) ≤ 64) hp hp' (h₂ _ hp hp') (by omega) hc hm ht
  intro G hg hi
  have hu' := c.system.population_limit (A := 105) hv (by omega) hg hi (by decide)
    (by decide) h₂ hh (by omega) (by omega)
  have := smooth_add_singular S G
  by_contra! h
  have hr := c.system.rounded_price hg hi (by decide) (by decide) h₂ hh
  rw [show (8*((zeroSet S G).card:ℤ)+8)/9 = 93 by omega] at hr
  have := zero_add_off S G
  omega

end Orchard.RealRows.ArrangementRuns

#print axioms Orchard.RealRows.ArrangementRuns.range103
