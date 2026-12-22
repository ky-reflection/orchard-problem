import Orchard.ArcRangeFailure
import Orchard.ArcRangeWide
import Orchard.ArcRangePrice
import Orchard.MixedSmooth

/-!
# The full small-complement branch from 282

The rounded price covers both the exterior pivots and those in the
smooth locus. For the last unresolved row count the actual exact
triples with two exterior originals. This improves the failure bound
on the same labels that produced the angular window.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open RealRows ProjectiveCubic ArcRange

variable {S : Finset Point} {F : OrchardPlane.Form ℝ} {C : Curve}
  {G : Type*} [AddCommGroup G] [DecidableEq G] {g : Point → G} {κ : G}

theorem GroupModel.failure_216 (h : GroupModel (smoothSet S F) κ g)
    (hf : F.full) (hl : F.noLine) (hv : Violates S)
    (hn : S.card = 283) (hm : (smoothSet S F).card = 216) :
    ((missingPairs κ ((smoothSet S F).image g)).card:ℤ) ≤ 11004 := by
  have hs := smoothSet_subset S F
  have hk : (S \ smoothSet S F).card = 67 := by
    rw [card_sdiff_of_subset hs,hn,hm]
  have hp := hv.paired_smooth hf hl (by omega) (by omega)
  dsimp only at hp
  rw [hn,hm,hk] at hp
  have ht := cross_pairs_exact hs
  rw [hm,hk] at ht
  have := hv.internal_budget hs
  have := h.core_failures hs
  omega

theorem ProjectiveCubic.exclude_216 (o : Pt C) (hv : Violates S)
    (hn : S.card = 283) (hm : (smoothSet S C.F).card = 216) : False := by
  let _ := asGroup o (medial C)
  have hs := smoothSet_subset S C.F
  have h := group_model o (medial C) S
  have hn' : priced.n = S.card := by rw [hn]; rfl
  have hm' : priced.m = (smoothSet S C.F).card := by rw [hm]; rfl
  have hb := h.arc_budget hs hv hn' hm'
  have hp : ArcProjection priced S (smoothSet S C.F) (star o o) (label o) := by
    intro P hc _ _
    have ht := pencil_grid_estimate o S 5 hc
    have hk : ((S \ smoothSet S C.F).card:ℤ) = priced.k := by
      rw [OrchardFibre.Frame.k,hn',hm',card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
    rw [hk] at ht
    exact ht.projection
  have hw := ready (of_decide_eq_true (Bool.and_eq_true_iff.mp checked216).1)
  obtain ⟨U,ψ,a,b,H⟩ := hb.window hw (h.short_arc hs hv hn' hm' hw hp)
  exact excludePrice checked216 (H.priced hb (h.failure_216 C.full C.noLine hv hn hm))

theorem Violates.price_cases (hv : Violates S) (hf : F.full) (hl : F.noLine)
    (hn : 282 ≤ S.card) (hk : (S \ smoothSet S F).card ≤ 114) :
    S.card = 283 ∧ ((smoothSet S F).card = 217 ∨ (smoothSet S F).card = 216) := by
  have hh : ((S.card:ℤ)-(S \ smoothSet S F).card) = (smoothSet S F).card := by
    have := card_sdiff_add_card_eq_card (smoothSet_subset S F)
    omega
  have hb : 63 ≤ (S \ smoothSet S F).card := by
    by_contra! h
    exact hv.not_ge (angular_small_upper hf hl hn (by omega))
  have hp : bill S.card (S \ smoothSet S F).card ≤ 90*OrchardDeepCut.f S.card-288 := by
    have hr := hv.paired_round hf hl (by omega)
    dsimp only at hr
    unfold bill
    dsimp only
    rw [hh]
    have := hv.budget
    unfold OrchardDeepCut.f
    omega
  have ha : (S.card:ℤ) ≤ 323 →
      (S.card:ℤ)-(S \ smoothSet S F).card <
        3*((S \ smoothSet S F).card:ℤ)+offset S.card := by
    intro hu
    have ht := hv.angular_cap hf hl (by omega) (by omega)
    dsimp only at ht
    omega
  have := ArcRange.price_cases (by omega) (by omega) (by omega) hp ha
  omega

theorem angular_tail_upper (hf : F.full) (hl : F.noLine) (hn : 282 ≤ S.card)
    (hk : (S \ smoothSet S F).card ≤ 114) : triples S ≤ formula S.card := by
  by_contra! hv
  obtain ⟨hn',hm⟩ := Violates.price_cases hv hf hl hn hk
  let C : Curve := ⟨F,hf,hl⟩
  let _ := infinite_points C
  obtain ⟨o⟩ := (inferInstance : Nonempty (Pt C))
  rcases hm with hm|hm
  · have hn'' : (wide 283 217).n = S.card := by rw [hn']; rfl
    have hm' : (wide 283 217).m = (smoothSet S F).card := by rw [hm]; rfl
    exact excludeRefined checked217 (angular_pattern o hv hn'' hm'
      (ready (of_decide_eq_true (Bool.and_eq_true_iff.mp checked217).1)))
  exact exclude_216 o hv hn' hm

end Orchard

#print axioms Orchard.GroupModel.failure_216
#print axioms Orchard.ProjectiveCubic.exclude_216
#print axioms Orchard.Violates.price_cases
#print axioms Orchard.angular_tail_upper
