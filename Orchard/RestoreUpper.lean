import Orchard.RestoreChart
import Orchard.CubicUpper

/-!
# Real cubic upper bounds in the quarter and spectral ranges

All restored points are constructed in one affine chart for each
selected closed coset. A singular original remains outside the smooth
locus. The arithmetic condition on the sizes is the only additional
input besides the hypotheses on the cubic.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open RealRows ProjectiveCubic
open OrchardPlane (Form)

variable {C : Curve} {S : Finset Point} {F : Form ℝ}

namespace ProjectiveCubic

theorem restored_upper (o : Pt C) (hm : Medial C)
    (hr : OrchardQuarter.Region (smoothSet S C.F).card (S \ smoothSet S C.F).card ∨
      1 ≤ (S \ smoothSet S C.F).card ∧
        239 * (S \ smoothSet S C.F).card + 10200 ≤ 70 * (smoothSet S C.F).card) :
    triples S ≤ formula S.card := by
  let _ := asGroup o hm
  by_contra! hv
  have h := group_model o hm S
  have hs := smoothSet_subset S C.F
  have hb := h.smooth_budget hs hv
  have hx := exterior_control o hm S
  have hsize : ((smoothSet S C.F).image (label o)).card + (S \ smoothSet S C.F).card = S.card := by
    rw [h.card_labels, Nat.add_comm, card_sdiff_add_card_eq_card hs]
  rw [← h.card_labels] at hr
  apply hv.not_ge
  rw [← hsize]
  rcases hr with hr | ⟨hk,hr⟩
  · exact hb.quarter_upper hr (twice_le_four o hm) (flexes_le_three o hm)
      (fun T hc _ _ => h.capacity hs hc hx)
      (fun T hc _ _ => (restore_counts o hm hv T hc).1)
  · exact hb.spectrum_linear_upper hk hr (twice_le_four o hm) (flexes_le_three o hm)
      (fun T hc _ => h.capacity hs hc hx)
      (fun T hc _ _ => (restore_counts o hm hv T hc).1)
      (fun T hc _ => (restore_counts o hm hv T hc).2)

end ProjectiveCubic

/-- In either range the case of no exterior points uses the smooth count. -/
theorem restored_cubic_upper (hf : F.full) (hl : F.noLine)
    (hr : (70 ≤ (smoothSet S F).card ∧
        4 * (S \ smoothSet S F).card + 14 ≤ (smoothSet S F).card) ∨
      239 * (S \ smoothSet S F).card + 10200 ≤ 70 * (smoothSet S F).card) :
    triples S ≤ formula S.card := by
  by_cases he : (S \ smoothSet S F).card = 0
  · have hm : 17 ≤ (smoothSet S F).card := by omega
    rw [card_sdiff_of_subset (smoothSet_subset S F)] at he
    have hs := eq_of_subset_of_card_le (smoothSet_subset S F)
      (show S.card ≤ (smoothSet S F).card by omega)
    have hu := smooth_upper hf hl hm
    rwa [hs] at hu
  let C : Curve := ⟨F,hf,hl⟩
  let _ := infinite_points C
  obtain ⟨o⟩ := (inferInstance : Nonempty (Pt C))
  apply restored_upper (S := S) o (medial C)
  change OrchardQuarter.Region (smoothSet S F).card (S \ smoothSet S F).card ∨
    1 ≤ (S \ smoothSet S F).card ∧
      239 * (S \ smoothSet S F).card + 10200 ≤ 70 * (smoothSet S F).card
  unfold OrchardQuarter.Region
  omega

theorem quarter_cubic_upper (hf : F.full) (hl : F.noLine) (hm : 70 ≤ (smoothSet S F).card)
    (hk : 4 * (S \ smoothSet S F).card + 14 ≤ (smoothSet S F).card) :
    triples S ≤ formula S.card :=
  restored_cubic_upper hf hl (.inl ⟨hm,hk⟩)

theorem spectral_cubic_upper (hf : F.full) (hl : F.noLine)
    (hk : 239 * (S \ smoothSet S F).card + 10200 ≤ 70 * (smoothSet S F).card) :
    triples S ≤ formula S.card :=
  restored_cubic_upper hf hl (.inr hk)

end Orchard

#print axioms Orchard.ProjectiveCubic.restored_upper
#print axioms Orchard.restored_cubic_upper
#print axioms Orchard.quarter_cubic_upper
#print axioms Orchard.spectral_cubic_upper
