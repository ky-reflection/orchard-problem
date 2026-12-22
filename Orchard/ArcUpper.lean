import Orchard.ArcPattern
import Orchard.ArcRealPencil
import Orchard.RestoreUpper

/-!
# The angular upper bound for a large real cubic at 75 through 89

The only additional input is the projection estimate for a finite
closed coset retaining all but at most one smooth original. The
missing-point pencil is proved directly by homogeneous chords.
Above the finite scan the quarter bound applies without projection.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open OrchardFibre RealRows

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {S W : Finset Point} {w : OrchardFibre.Frame} {κ : G} {g : Point → G}

theorem GroupModel.fibre_upper (h : GroupModel W κ g) (hs : W ⊆ S)
    (hn : w.n = S.card) (hm : w.m = W.card) (hw : w.valid = true)
    (hp : ArcProjection w S W κ g)
    (he : ArcPencil κ (W.image g) (S \ W).card (labelledDefects S W g)) :
    triples S ≤ formula S.card := by
  by_contra! hv
  have hb := h.arc_budget hs hv hn hm
  exact hb.conflict he (h.short_arc hs hv hn hm (w.ready (Bool.and_eq_true_iff.mp hw).1) hp) hw

namespace ProjectiveCubic

variable {C : Curve}

theorem fibre_upper (o : Pt C) (hl : 75 ≤ S.card) (hu : S.card ≤ 89)
    (ha : start S.card ≤ (smoothSet S C.F).card) (hb : (smoothSet S C.F).card ≤ top S.card) :
    letI := asGroup o (medial C)
    let w := frame S.card (smoothSet S C.F).card
    ArcProjection w S (smoothSet S C.F) (star o o) (label o) → triples S ≤ formula S.card := by
  let _ := asGroup o (medial C)
  intro w hp
  have hw : w.valid = true := arc_range_valid (by omega) (by omega) ha hb
  exact (group_model o (medial C) S).fibre_upper (smoothSet_subset S C.F) rfl rfl hw hp
    (arc_pencil o (medial C) S)

theorem large_fibre_upper (o : Pt C) (hl : 75 ≤ S.card) (hu : S.card ≤ 89)
    (ha : start S.card ≤ (smoothSet S C.F).card) :
    letI := asGroup o (medial C)
    let w := frame S.card (smoothSet S C.F).card
    ((smoothSet S C.F).card ≤ top S.card →
      ArcProjection w S (smoothSet S C.F) (star o o) (label o)) →
      triples S ≤ formula S.card := by
  let _ := asGroup o (medial C)
  intro w hp
  by_cases hb : ((smoothSet S C.F).card:ℤ) ≤ top S.card
  · exact fibre_upper o hl hu ha hb (hp hb)
  apply quarter_cubic_upper C.full C.noLine
  · unfold top at hb
    omega
  rw [card_sdiff_of_subset (smoothSet_subset S C.F)]
  unfold top at hb
  omega

end ProjectiveCubic
end Orchard

#print axioms Orchard.GroupModel.fibre_upper
#print axioms Orchard.ProjectiveCubic.fibre_upper
#print axioms Orchard.ProjectiveCubic.large_fibre_upper
