import Orchard.PencilBound

/-!
# A common smooth-support ceiling for the finite price tables

The quarter bound suffices above the top of the angular window.
The angular proof handles the extra support sizes at 75 through 89.
These statements concern all smooth originals of the given cubic.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open RealRows OrchardFibre

variable {S : Finset Point} {F : OrchardPlane.Form ℝ}

theorem Violates.smooth_top (hv : Violates S) (hf : F.full) (hl : F.noLine) :
    ((smoothSet S F).card : ℤ) ≤ top S.card := by
  by_contra! hh
  unfold top at hh
  rw [max_lt_iff] at hh
  apply hv.not_ge
  apply quarter_cubic_upper hf hl (by omega)
  rw [card_sdiff_of_subset (smoothSet_subset S F)]
  omega

theorem Violates.quarter_cap (hv : Violates S) (hf : F.full) (hl : F.noLine)
    (hn : 83 ≤ S.card) :
    ((smoothSet S F).card : ℤ) ≤ (4*(S.card:ℤ)+13)/5 := by
  have ht := hv.smooth_top hf hl
  unfold top at ht
  rw [max_eq_right (by omega : (69:ℤ) ≤ (4*(S.card:ℤ)+13)/5)] at ht
  exact ht

theorem Violates.smooth_cap (hv : Violates S) (hf : F.full) (hl : F.noLine)
    (hn : 75 ≤ S.card) :
    ((smoothSet S F).card : ℤ) < start S.card := by
  by_cases hu : S.card ≤ 89
  · by_contra! hh
    exact hv.not_ge (angular_cubic_upper hf hl hn hu hh)
  have he : start S.card = top S.card+1 := by
    unfold start last
    split_ifs <;> omega
  rw [he]
  have := hv.smooth_top hf hl
  omega

theorem Violates.curve_cap (hv : Violates S) (hf : F.full) (hl : F.noLine)
    (hn : 80 ≤ S.card) :
    ((smoothSet S F).card : ℤ) ≤ last S.card := by
  have ht := hv.smooth_cap hf hl (by omega)
  unfold start at ht
  split_ifs at ht <;> omega

theorem Violates.fan_cap (hv : Violates S) (hf : F.full) (hl : F.noLine)
    (hn : 83 ≤ S.card) :
    let m := ((smoothSet S F).card : ℤ)
    m < 4*((S.card:ℤ)-m)+14 := by
  have := hv.quarter_cap hf hl hn
  intro m
  omega

end Orchard

#print axioms Orchard.Violates.smooth_top
#print axioms Orchard.Violates.quarter_cap
#print axioms Orchard.Violates.smooth_cap
#print axioms Orchard.Violates.curve_cap
#print axioms Orchard.Violates.fan_cap
