import Orchard.PencilDirection
import Orchard.PencilChartTotal

/-!
# Unconditional finite closed-grid projection and angular bound

The projective pencil, ordered root lifts and common site spacing
give the full scan certificate at every exterior point. Summing
over the actual exterior originals supplies the projection input
of the angular proof. No cyclic projection, classification of the
real group, or translated-overlap assumption is needed.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open RealRows ProjectiveCubic Restoration OrchardFibre
open OrchardPlane (Form)

variable {C : Curve} {P : Finset (Pt C)} {S : Finset Point} {F : Form ℝ}

namespace ProjectiveCubic

theorem GridClosed.pencil (hc : GridClosed P) (E : Point)
    (he : C.F.value E.1 E.2 ≠ 0) (t : ℤ) :
    GridTotal P.card 1 t (gridDirections P (gridDirection E)).card := by
  obtain ⟨p,hp,hclear,hcut⟩ := (PencilAxes.affine C E he).choose_chart hc
  have hh := PencilAxes.marks_cover hclear (E := E) hp
  have hm : ∀ u ∈ p.marks P, p.Marked P u := fun _ h => (mem_filter.mp h).2
  exact GridTotal.mono (Int.ofNat_le.mpr hh) (PencilAxes.chart_total hc hm hcut t)

theorem GridClosed.gridMarks_total (hc : GridClosed P) (E : Point) (t : ℤ) :
    GridTotal P.card 1 t (gridMarks P E).card := by
  unfold gridMarks
  split
  · rw [card_empty,Nat.cast_zero]
    exact GridTotal.none _ _ (Int.natCast_nonneg _)
  rename_i he
  exact hc.pencil E he t

theorem pencil_grid_estimate (o : Pt C) (S : Finset Point) (t : ℤ) :
    letI := asGroup o (medial C)
    CompletionClosed (star o o) P →
    GridTotal P.card (S \ smoothSet S C.F).card t
      (twos S (retained (smoothSet S C.F) (label o) P)).card := by
  let _ := asGroup o (medial C)
  intro hc
  have h := gridClosed_of_completion o hc
  have hh := Int.ofNat_le.mpr
    ((card_le_card (grid_cover o (medial C) S hc)).trans card_biUnion_le)
  rw [Nat.cast_sum] at hh
  exact GridTotal.mono hh (GridTotal.family _ _ (fun E _ => h.gridMarks_total E t))

theorem pencil_projection (o : Pt C) :
    letI := asGroup o (medial C)
    let w := frame S.card (smoothSet S C.F).card
    ArcProjection w S (smoothSet S C.F) (star o o) (label o) := by
  let _ := asGroup o (medial C)
  intro w P hc _ _
  have hh := pencil_grid_estimate o S 5 hc
  have hk : ((S \ smoothSet S C.F).card:ℤ) = w.k := by
    rw [card_sdiff_of_subset (smoothSet_subset S C.F),
      Nat.cast_sub (card_le_card (smoothSet_subset S C.F))]
    rfl
  rw [hk] at hh
  exact hh.projection

end ProjectiveCubic

theorem angular_cubic_upper (hf : F.full) (hl : F.noLine)
    (hn : 75 ≤ S.card) (hu : S.card ≤ 89)
    (ha : start S.card ≤ (smoothSet S F).card) :
    triples S ≤ formula S.card := by
  let C : Curve := ⟨F,hf,hl⟩
  let _ := infinite_points C
  obtain ⟨o⟩ := (inferInstance : Nonempty (Pt C))
  exact large_fibre_upper o hn hu ha (fun _ => pencil_projection o)

end Orchard

#print axioms Orchard.ProjectiveCubic.GridClosed.pencil
#print axioms Orchard.ProjectiveCubic.pencil_grid_estimate
#print axioms Orchard.ProjectiveCubic.pencil_projection
#print axioms Orchard.angular_cubic_upper
