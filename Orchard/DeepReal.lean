import Orchard.DeepCoset
import Orchard.DeepCounts
import Orchard.RestoreUpper

/-!
# Deep cut inputs from a real irreducible cubic

Use the same smooth labels for the defect count, every translation
gap and the enlarged projective configuration in the restored case.
The frame here only records the two cardinalities for the degree
budget. No angular scan or projection hypothesis is needed.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open Restoration RealRows ProjectiveCubic

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {S W : Finset Point} {κ : G} {g : Point → G} {F : OrchardPlane.Form ℝ}

theorem GroupModel.deep_input (h : GroupModel W κ g) (hs : W ⊆ S) (hv : Violates S)
    (hrestore : ∀ C, CompletionClosed κ C →
      RestoredCounts κ (W.image g) C (S \ W).card (triples S)) :
    OrchardDeepCut.Input S.card W.card (S \ W).card (deepLoss S W) := by
  have hw := h.arc_budget (w := OrchardFibre.frame S.card W.card) hs hv rfl rfl
  have hg : ((labelledDefects S W g).card:ℤ) ≤ 2*(internalDefects S W:ℤ) := by
    have ht : (labelledDefects S W g).card ≤ (defectBlock S W W).card := card_image_le
    rw [card_defectBlock_self] at ht
    exact_mod_cast ht
  have hrest (C : Finset G) (hc : CompletionClosed κ C) :
      OrchardDeepCut.Restored (W.image g ∩ C).card ((S \ W).card+(↑(W.image g \ C).card:ℤ))
        (C \ W.image g).card (missingPairs κ (W.image g ∩ C)).card := by
    have hr := (hrestore C hc).restore_le
    dsimp only at hr
    have hn : ((W.image g).card:ℤ)+(S \ W).card=S.card := by
      rw [h.card_labels,← Nat.cast_add,Nat.add_comm,card_sdiff_add_card_eq_card hs]
    rw [hn] at hr
    exact hr.trans (by linarith only [hv.deep_bound])
  have hx := Int.ofNat_lt.mpr hv
  refine OrchardDeepCut.input_of_cut (a := internalDefects S W)
    (a' := internalDefects S (S \ W)) (z := cut S W) (Y := (inner S (S \ W)).card)
    (h := (triples S:ℤ)-formula S.card-1) (B := 2*((twos S W).card:ℤ))
    (d := (missingPairs κ (W.image g)).card)
    (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    (cut_heavy hs) (deepLoss_eq hs) ?_ ?_
  · have he := excess_equation S
    rw [defects_cut hs] at he
    push_cast at he
    exact he
  · have := h.core_failures hs
    rw [card_defectBlock_self] at this
    omega
  intro M H hM hH hA
  have hv' := hw.deep_witness hg hrest hM hH (by rwa [h.card_labels])
  rwa [h.card_labels] at hv'

theorem deep_cubic_input (hf : F.full) (hl : F.noLine) (hv : Violates S) :
    let W := smoothSet S F
    OrchardDeepCut.Input S.card W.card ((S.card:ℤ)-W.card) (deepLoss S W) := by
  let C : Curve := ⟨F,hf,hl⟩
  let _ := infinite_points C
  obtain ⟨o⟩ := (inferInstance : Nonempty (Pt C))
  intro W
  have hs := smoothSet_subset S C.F
  let _ := asGroup o (medial C)
  have h := (group_model o (medial C) S).deep_input hs hv
    (fun T hc => (restore_counts o (medial C) hv T hc).1)
  rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)] at h
  exact h

end Orchard

#print axioms Orchard.GroupModel.deep_input
#print axioms Orchard.deep_cubic_input
