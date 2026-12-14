import Orchard.ArcRangeSmall
import Orchard.DeepCap

/-!
# Real angular exclusions beyond the first scan

The closed-grid pencil estimate applies to any frame with the true
two sizes. For a curve with a singular original, the complement in
all of these statements includes that original.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open RealRows ProjectiveCubic OrchardFibre

variable {S : Finset Point} {F : OrchardPlane.Form ℝ} {C : Curve} {w : OrchardFibre.Frame}

theorem ProjectiveCubic.angular_pattern (o : Pt C) (hv : Violates S)
    (hn : w.n = S.card) (hm : w.m = (smoothSet S C.F).card) (hw : w.Ready) :
    w.Pattern := by
  let _ := asGroup o (medial C)
  have hs := smoothSet_subset S C.F
  have h := group_model o (medial C) S
  have hp : ArcProjection w S (smoothSet S C.F) (star o o) (label o) := by
    intro P hc _ _
    have ht := pencil_grid_estimate o S 5 hc
    have hk : ((S \ smoothSet S C.F).card:ℤ) = w.k := by
      rw [OrchardFibre.Frame.k,hn,hm,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
    rw [hk] at ht
    exact ht.projection
  exact (h.arc_budget hs hv hn hm).pattern (arc_pencil o (medial C) S)
    (h.short_arc hs hv hn hm hw hp)

theorem angular_range_upper (hf : F.full) (hl : F.noLine)
    (hn : w.n = S.card) (hm : w.m = (smoothSet S F).card)
    (hw : ArcRange.check w = true) : triples S ≤ formula S.card := by
  let C : Curve := ⟨F,hf,hl⟩
  let _ := infinite_points C
  obtain ⟨o⟩ := (inferInstance : Nonempty (Pt C))
  by_contra! hv
  exact ArcRange.exclude hw (angular_pattern o hv hn hm
    (ArcRange.ready (of_decide_eq_true (Bool.and_eq_true_iff.mp hw).1)))

theorem angular_small_upper (hf : F.full) (hl : F.noLine) (hn : 282 ≤ S.card)
    (hk : (S \ smoothSet S F).card ≤ 62) :
    triples S ≤ formula S.card := by
  by_contra! hv
  have hm := Violates.fan_cap hv hf hl (by omega)
  have hsub := smoothSet_subset S F
  rw [card_sdiff_of_subset hsub] at hk
  have hw := ArcRange.verified (n := S.card) (m := (smoothSet S F).card)
    (by omega) (by omega) hm
  exact hv.not_ge (angular_range_upper hf hl rfl rfl hw)

theorem angular_price_upper (hf : F.full) (hl : F.noLine) (hn : 282 ≤ S.card)
    (hk : (S \ smoothSet S F).card ≤ 118)
    (hp : let n := (S.card:ℤ)
          let m := ((smoothSet S F).card:ℤ)
          let k := n-m
          8*m*k+9*m*(k+8)-9*k*(k-1) ≤ 9*(87*n-630)) :
    triples S ≤ formula S.card := by
  rw [card_sdiff_of_subset (smoothSet_subset S F)] at hk
  have h := ArcRange.simple_price (n := S.card) (m := (smoothSet S F).card)
    (by omega) (by omega) hp
  apply angular_small_upper hf hl hn
  rw [card_sdiff_of_subset (smoothSet_subset S F)]
  omega

end Orchard

#print axioms Orchard.ProjectiveCubic.angular_pattern
#print axioms Orchard.angular_range_upper
#print axioms Orchard.angular_small_upper
#print axioms Orchard.angular_price_upper
