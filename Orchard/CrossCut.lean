import Orchard.CrossCap
import Orchard.ArcRangeParity
import Orchard.StripExteriorRows
import Orchard.Cuts

/-!
# Paying at the cut of a cubic with 102 original points

The cheapest possible exterior cover has eleven strips and three
holes. All three holes must be zeros. Parity forces at least one
defect there, which can also be seen from its interior endpoint.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows.ArrangementRuns
open OrchardPlane (Form)
open OrchardTail (Pivot)
open OrchardLosses (total)

variable {S : Finset Point} {p : Point} {F : Form ℝ} (c : ArrangementRuns S)

theorem off102 (hn : 815 ≤ S.card) (hf : F.full) (hg : F.noLine)
    (ht : (zeroSet S F).card = 102) (hp : p ∈ S \ zeroSet S F) :
    275 ≤ 3 * (c.system.pivot p).charge +
      2 * ((defectNeighbors S p ∩ zeroSet S F).card:ℤ) := by
  obtain ⟨hs,hp⟩ := mem_sdiff.mp hp
  have ho : p ∈ offSet S F := mem_offSet.mpr
    ⟨hs,fun he => hp (mem_zeroSet.mpr ⟨hs,he⟩)⟩
  have hr : 0 ≤ c.rowHits p F := by
    have h := OrchardLosses.total_le (c.runs p) (f := fun _ => 0)
      (g := fun d => ((zeroSet S F ∩ d.rows p).card : ℤ)) (fun _ _ => by omega)
    rw [OrchardLosses.total_const,mul_zero] at h
    exact h
  have he := c.exterior_rows hf hg ho
  have hi := card_le_card (inter_subset_right (s₁ := zeroSet S F) (s₂ := c.system.holes p))
  by_cases hb : 92 ≤ (c.system.pivot p).charge
  · omega
  have hh := c.system.holes_card p
  have ha : (c.system.pivot p).charge = 91 ∧
      (zeroSet S F ∩ c.system.holes p).card = (c.system.holes p).card := by
    unfold Pivot.charge at *
    omega
  have hl : c.system.holes p ⊆ zeroSet S F := by
    rw [← eq_of_subset_of_card_le inter_subset_right ha.2.ge]
    exact inter_subset_left
  have hx := c.system.charge_parity c.paths hs
  have hd := degree_parity hs
  rw [inter_eq_left.mpr (Subset.trans (c.mandatory hs) hl),← defectDegree]
  omega

theorem in102 (hv : Violates S) (hn : 815 ≤ S.card) (hl : maxLine S ≤ 37)
    (hb : total c.system.pivots Pivot.charge + 648 ≤
      90 * ((S.card : ℤ) - (highPoints S).card)) (hp : p ∈ S) :
    216 + 2 * (defectDegree S p : ℤ) ≤ 3 * (c.system.pivot p).charge +
      (if p ∈ highPoints S then 270 else 0) := by
  have := c.degree_le_holes hp
  split
  · rw [Pivot.charge,System.count]
    omega
  next h =>
    have ht := clean_span c (s := 98) (by omega) hp h (by omega) (by
      intro G hh hi k hk
      have := c.population102 hv hn hl hb hh hi
      omega)
    unfold Pivot.charge
    omega

end Orchard.RealRows.ArrangementRuns

#print axioms Orchard.RealRows.ArrangementRuns.off102
#print axioms Orchard.RealRows.ArrangementRuns.in102
