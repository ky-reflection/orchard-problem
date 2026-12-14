import Orchard.RimUpper

/-!
# Limiting all cubic populations in the range below 986

A long line uses enough of the deficit to lower the average price.
Otherwise the maximal size of a strip improves the minimum price
twice, and each exterior pivot is rounded separately.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows.ArrangementRuns

open OrchardPlane (Form)
open OrchardTail (Pivot)
open OrchardLosses (total)

variable {S : Finset Point} {F : Form ℝ} (c : ArrangementRuns S)

theorem line37 (hv : Violates S) (hn : 875 ≤ S.card) (hu : S.card < 986)
    (hb : total c.system.pivots Pivot.charge + 648 + 22 * (richCost S : ℤ) ≤
      90 * ((S.card : ℤ) - (highPoints S).card)) : maxLine S ≤ 37 := by
  by_contra! h
  have := rich_line_cost S (by omega)
  have he := Int.mul_le_mul_of_nonneg_right (show (38:ℤ) ≤ (maxLine S : ℤ) by omega)
    (show 0 ≤ (maxLine S : ℤ)-1 by omega)
  have hx : 703 ≤ (richCost S : ℤ) := by linarith
  have ht : total c.system.pivots Pivot.charge ≤
      75 * ((S.card : ℤ) - (highPoints S).card) := by omega
  obtain ⟨p,hp,hh,hc,hm⟩ := c.system.min_clean hv ht
  exact c.system.whole_step hv c.paths (by decide : (9:ℤ) ≤ 9) (by omega)
    (by omega) (by decide : (0:ℤ) ≤ 0) hp hh (c.system.charge_nonneg p) (by omega) hc hm ht

theorem population102 (hv : Violates S) (hn : 815 ≤ S.card) (hl : maxLine S ≤ 37)
    (hb : total c.system.pivots Pivot.charge + 648 ≤
      90 * ((S.card : ℤ) - (highPoints S).card)) (hf : F.full) (hg : F.noLine) :
    (zeroSet S F).card ≤ 102 := by
  have h₀ (q : Point) (_ : q ∈ S) (_ : q ∉ highPoints S) := c.system.charge_nonneg q
  have h₁ (G : Form ℝ) (hh : G.full) (hq : G.noLine) : (zeroSet S G).card ≤ 117 := by
    have hu := c.system.population_limit (A := 118) hv (by omega) hh hq (by decide)
      (by decide) h₀ hb (by omega) (by omega)
    omega
  have h₂ (q : Point) (hq : q ∈ S) (he : q ∉ highPoints S) :
      64 ≤ (c.system.pivot q).charge := by
    have := clean_span c (s := 114) (by omega) hq he (by omega) (by
      intro G hh hi k hk
      have := h₁ G hh hi
      omega)
    have := (c.system.pivot q).holes_nn
    unfold Pivot.charge
    omega
  have h₃ (G : Form ℝ) (hh : G.full) (hi : G.noLine) : (zeroSet S G).card ≤ 103 := by
    have hu := c.system.population_limit (A := 105) hv (by omega) hh hi (by decide)
      (by decide) h₂ hb (by omega) (by omega)
    by_contra! h
    have hr := c.system.rounded_price hh hi (by decide) (by decide) h₂ hb
    rw [show (8*((zeroSet S G).card:ℤ)+8)/9 = 93 by omega] at hr
    have := zero_add_off S G
    omega
  have h₄ (q : Point) (hq : q ∈ S) (he : q ∉ highPoints S) :
      72 ≤ (c.system.pivot q).charge := by
    have := clean_span c (s := 100) (by omega) hq he (by omega) (by
      intro G hh hi k hk
      have := h₃ G hh hi
      omega)
    have := (c.system.pivot q).holes_nn
    unfold Pivot.charge
    omega
  by_contra! h
  have := h₃ F hf hg
  have hr := c.system.rounded_price hf hg (by decide) (by decide) h₄ hb
  rw [show (8*((zeroSet S F).card:ℤ)+8)/9 = 92 by omega] at hr
  have := zero_add_off S F
  omega

end Orchard.RealRows.ArrangementRuns

#print axioms Orchard.RealRows.ArrangementRuns.line37
#print axioms Orchard.RealRows.ArrangementRuns.population102
