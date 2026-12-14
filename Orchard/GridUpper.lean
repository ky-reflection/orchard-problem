import Orchard.GridReal

/-!
# Reduction of the angular range to two geometric facts

The hypotheses here concern paths of smooth roots over one exterior
point, and overlaps of a chord relation with a translate. No list of
integer costs or bound on the number of exact triples is supplied.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.ProjectiveCubic
open RealRows Restoration OrchardFibre

variable {C : Curve} {S : Finset Point} {P : Finset (Pt C)}

/-- The sharper pencil estimate retains one grid site per interval. -/
theorem grid_estimate (o : Pt C) (hm : Medial C) (S : Finset Point) (t : ℕ) :
    letI := asGroup o hm
    CompletionClosed (star o o) P → 3*t ≤ P.card →
    (∀ E ∈ S \ smoothSet S C.F, C.F.value E.1 E.2 ≠ 0 →
      (gridDirections P (gridDirection E)).Nonempty → GridGeometry (star o o) P E) →
    GridTotal P.card (S \ smoothSet S C.F).card t
      (twos S (retained (smoothSet S C.F) (label o) P)).card := by
  let _ := asGroup o hm
  intro hc ht hp
  apply GridTotal.mono _ (grid_sum hc ht hp)
  have hh := Int.ofNat_le.mpr ((card_le_card (grid_cover o hm S hc)).trans card_biUnion_le)
  rwa [Nat.cast_sum] at hh

def GridLaws (o : Pt C) (S : Finset Point) : Prop :=
  letI := asGroup o (medial C)
  let U := (smoothSet S C.F).image (label o)
  ∀ P : Finset (Pt C), CompletionClosed (star o o) P → (U \ P).card ≤ 1 →
    59 ≤ (U ∩ P).card → ∀ E ∈ S \ smoothSet S C.F, C.F.value E.1 E.2 ≠ 0 →
      (gridDirections P (gridDirection E)).Nonempty → GridGeometry (star o o) P E

theorem arc_projection (o : Pt C) (hp : GridLaws o S) :
    letI := asGroup o (medial C)
    let w := frame S.card (smoothSet S C.F).card
    ArcProjection w S (smoothSet S C.F) (star o o) (label o) := by
  let _ := asGroup o (medial C)
  intro w P hc ho hu
  have ht : 3*5 ≤ P.card := le_trans (by decide : 3*5 ≤ 59)
    (hu.trans (card_le_card inter_subset_right))
  have hh := grid_estimate o (medial C) S 5 hc ht (hp P hc ho hu)
  have hk : ((S \ smoothSet S C.F).card:ℤ) = w.k := by
    rw [card_sdiff_of_subset (smoothSet_subset S C.F),
      Nat.cast_sub (card_le_card (smoothSet_subset S C.F))]
    rfl
  rw [hk] at hh
  exact hh.projection

theorem large_grid_upper (o : Pt C) (hl : 75 ≤ S.card) (hu : S.card ≤ 89)
    (ha : start S.card ≤ (smoothSet S C.F).card)
    (hp : (smoothSet S C.F).card ≤ top S.card → GridLaws o S) :
    triples S ≤ formula S.card :=
  large_fibre_upper o hl hu ha (fun hb => arc_projection o (hp hb))

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.grid_estimate
#print axioms Orchard.ProjectiveCubic.arc_projection
#print axioms Orchard.ProjectiveCubic.large_grid_upper
