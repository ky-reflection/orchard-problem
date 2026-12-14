import Orchard.ArcRangeReal
import Orchard.ArcRangeBand

/-!
# Real support caps for the wider angular scan

The complement includes any singular original. The angular test
takes over at the first size just below the quarter boundary.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open RealRows ProjectiveCubic

variable {S : Finset Point} {F : OrchardPlane.Form ℝ}

theorem Violates.angular_cap (hv : Violates S) (hf : F.full) (hl : F.noLine)
    (hn : 90 ≤ S.card) (hu : S.card ≤ 323) :
    let m := ((smoothSet S F).card:ℤ)
    m < 3*((S.card:ℤ)-m)+ArcRange.offset S.card := by
  intro m
  by_contra! h
  have ht := ArcRange.verifiedBand (by omega) (by omega) h (hv.fan_cap hf hl (by omega))
  let C : Curve := ⟨F,hf,hl⟩
  let _ := infinite_points C
  obtain ⟨o⟩ := (inferInstance : Nonempty (Pt C))
  exact ArcRange.excludeRefined ht (angular_pattern o hv rfl rfl
    (ArcRange.ready (of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1)))

theorem angular_band_upper (hf : F.full) (hl : F.noLine)
    (hn : 90 ≤ S.card) (hu : S.card ≤ 323)
    (hk : 3*(S \ smoothSet S F).card+(if S.card%2=0 then 14 else 21) ≤
      (smoothSet S F).card) : triples S ≤ formula S.card := by
  by_contra! hv
  have h := Violates.angular_cap hv hf hl hn hu
  dsimp only [ArcRange.offset] at h
  rw [card_sdiff_of_subset (smoothSet_subset S F)] at hk
  split_ifs at hk h <;> omega

end Orchard

#print axioms Orchard.Violates.angular_cap
#print axioms Orchard.angular_band_upper
