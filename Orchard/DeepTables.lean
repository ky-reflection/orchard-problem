import Orchard.DeepReal
import triples.orchard_curve_bill
import triples.orchard_close_bill

/-!
# Internal directions allowed by the large-curve tables

The local count charges each exact triple of the original set lying in
the smooth locus six times. All three cut budgets use the very same
count and loss. The ceiling for small supports is the ordered pair count.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open Restoration RealRows
open OrchardFan (cutBase)

variable {S W : Finset Point} {F : OrchardPlane.Form ℝ}

theorem deepLoss_exact (hs : W ⊆ S) :
    6*((inner S W).card:ℤ) = cutBase S.card W.card - deepLoss S W := by
  rw [cutBase,deepLoss,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  ring

theorem cubic_pure (hf : F.full) (hl : F.noLine) (S : Finset Point) :
    let W := smoothSet S F
    6*((inner S W).card:ℤ) ≤ OrchardFan.pure W.card := by
  intro W
  have hs : W ⊆ S := smoothSet_subset S F
  unfold OrchardFan.pure
  split
  · have hh := inner_le S W
    rw [inter_eq_right.mpr hs] at hh
    have h₁₇ : 17 ≤ W.card := by omega
    have hu := Int.ofNat_le.mpr (hh.trans (smooth_upper hf hl h₁₇))
    have he := six_formula W.card
    split at he <;> linarith only [hu, he]
  have hh := internal_pairs S W
  rw [inter_eq_right.mpr hs] at hh
  rw [← cast_pairs]
  omega

theorem cubic_cut (hf : F.full) (hl : F.noLine) (hv : Violates S) :
    let W := smoothSet S F
    OrchardCurve.Cut S.card W.card (6*((inner S W).card:ℤ)) := by
  have hs := smoothSet_subset S F
  exact ⟨_,hv.deep_nonneg hs,(deepLoss_exact hs).le,fun _ => deep_cubic_input hf hl hv⟩

theorem cubic_fan_cut (hf : F.full) (hl : F.noLine) (hv : Violates S) :
    let W := smoothSet S F
    OrchardFan.Cut S.card W.card (6*((inner S W).card:ℤ)) := by
  obtain ⟨w,hw,he,h⟩ := cubic_cut hf hl hv
  exact ⟨w,hw,he,fun _ _ hm _ => h hm⟩

theorem cubic_curve_allowed (hf : F.full) (hl : F.noLine) (hv : Violates S) :
    let W := smoothSet S F
    6*((inner S W).card:ℤ) ≤ OrchardCurve.allowed S.card W.card :=
  OrchardCurve.afterCut (cubic_pure hf hl S) (cubic_cut hf hl hv)

theorem cubic_fan_allowed (hf : F.full) (hl : F.noLine) (hv : Violates S) :
    let W := smoothSet S F
    6*((inner S W).card:ℤ) ≤ OrchardFan.allowed S.card W.card :=
  OrchardFan.afterCut (cubic_pure hf hl S) (cubic_fan_cut hf hl hv)

theorem cubic_close_allowed (hf : F.full) (hl : F.noLine) (hv : Violates S) :
    let W := smoothSet S F
    6*((inner S W).card:ℤ) ≤ OrchardClose.allowed S.card W.card :=
  OrchardClose.afterCut (cubic_pure hf hl S) (cubic_cut hf hl hv)

end Orchard

#print axioms Orchard.cubic_pure
#print axioms Orchard.cubic_cut
#print axioms Orchard.cubic_fan_cut
#print axioms Orchard.cubic_curve_allowed
#print axioms Orchard.cubic_fan_allowed
#print axioms Orchard.cubic_close_allowed
