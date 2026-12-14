import Orchard.CubicMedial
import Orchard.StarUpper

/-!
# Real upper bounds on and near a line-free cubic

These entries take the equations of a real full cubic with no line
component. They include singular cubics. The singular original, if
present, is counted outside the smooth locus. The retained-strip entry
still needs its budget and the classification of reducible supports.
-/

noncomputable section
open scoped Classical

namespace Orchard

open RealRows ProjectiveCubic
open OrchardPlane (Form)

theorem ProjectiveCubic.medial (C : Curve) : Medial C := star_medial

variable {S : Finset Point} {F : Form ℝ}

private theorem use_curve (P : Form ℝ → Prop) (hf : F.full) (hl : F.noLine)
    (h : ∀ C : Curve, Medial C → P C.F) : P F :=
  h ⟨F,hf,hl⟩ (medial _)

theorem smooth_upper (hf : F.full) (hl : F.noLine)
    (hm : 17 ≤ (smoothSet S F).card) :
    triples (smoothSet S F) ≤ formula (smoothSet S F).card :=
  use_curve (fun G => 17 ≤ (smoothSet S G).card →
    triples (smoothSet S G) ≤ formula (smoothSet S G).card) hf hl
    (fun _ h => smooth_upper_of_medial (S := S) h) hm

theorem on_cubic_upper (hf : F.full) (hl : F.noLine) (hn : 17 ≤ S.card)
    (h : ∀ p ∈ S, F.value p.1 p.2 = 0 ∧ F.smooth p) :
    triples S ≤ formula S.card := by
  have he : smoothSet S F = S :=
    Finset.Subset.antisymm (smoothSet_subset S F) fun p hp => mem_smoothSet.mpr ⟨hp, h p hp⟩
  have hu := smooth_upper (S := S) hf hl (by rwa [he])
  rwa [he] at hu

theorem small_complement_upper (hf : F.full) (hl : F.noLine)
    (hs : OrchardLosses.Small (smoothSet S F).card (S \ smoothSet S F).card) :
    triples S ≤ formula S.card :=
  small_upper_of_medial (S := S) (medial ⟨F,hf,hl⟩) hs

theorem near_cubic_upper (hf : F.full) (hl : F.noLine)
    (hm : 161 ≤ (smoothSet S F).card)
    (hcut : 64 * ((S \ smoothSet S F).card + 4) ≤ 15 * ((smoothSet S F).card - 4)) :
    triples S ≤ formula S.card := by
  by_cases he : (S \ smoothSet S F).card = 0
  · rw [Finset.card_sdiff_of_subset (smoothSet_subset S F)] at he
    have h := Finset.eq_of_subset_of_card_le (smoothSet_subset S F)
      (show S.card ≤ (smoothSet S F).card by omega)
    have hu := smooth_upper (S := S) hf hl (by omega)
    rwa [h] at hu
  exact small_complement_upper (S := S) hf hl ⟨by omega, by omega, by omega⟩

theorem Violates.cubic_tests (h : Violates S) (hf : F.full) (hl : F.noLine) :
    CubicTests S F := use_curve (CubicTests S) hf hl (fun _ hm => tests_of_medial hm h)

theorem RealRows.System.tested (c : System S) (hv : Violates S) : c.Tested :=
  tested_of_medial medial c hv

theorem RealRows.System.upper_of_classified (c : System S) (hn : 1400 ≤ S.card)
    (hb : c.Budget) (hc : c.Classified) :
    triples S ≤ formula S.card :=
  strip_upper_of_medial medial c hn hb hc

end Orchard

#print axioms Orchard.ProjectiveCubic.medial
#print axioms Orchard.smooth_upper
#print axioms Orchard.on_cubic_upper
#print axioms Orchard.small_complement_upper
#print axioms Orchard.near_cubic_upper
#print axioms Orchard.Violates.cubic_tests
#print axioms Orchard.RealRows.System.tested
#print axioms Orchard.RealRows.System.upper_of_classified
