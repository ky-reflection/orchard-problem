import Orchard.Twice
import Orchard.Flex
import Orchard.StarProjection
import Orchard.StripSystem

/-!
# Two real upper bounds from the medial law

The point set and the cubic are arbitrary. Neither the fixed-sum group
model nor the exterior, doubling or tripling estimates are parameters.
The last theorem discharges the smooth tests of a retained strip system.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.ProjectiveCubic

open RealRows
variable {C : Curve} {S : Finset Point}

theorem smooth_upper_of_medial (hm : Medial C) (hs : 17 ≤ (smoothSet S C.F).card) :
    triples (smoothSet S C.F) ≤ formula (smoothSet S C.F).card := by
  let _ := infinite_points C
  obtain ⟨o⟩ := (inferInstance : Nonempty (Pt C))
  let _ := asGroup o hm
  exact (group_model o hm S).upper hs (twice_le_four o hm) (flexes_le_three o hm)

theorem small_upper_of_medial (hm : Medial C)
    (hs : OrchardLosses.Small (smoothSet S C.F).card (S \ smoothSet S C.F).card) :
    triples S ≤ formula S.card := by
  let _ := infinite_points C
  obtain ⟨o⟩ := (inferInstance : Nonempty (Pt C))
  let _ := asGroup o hm
  exact (group_model o hm S).small_upper (smoothSet_subset S C.F) (exterior_control o hm S) hs
    (twice_le_four o hm) (flexes_le_three o hm)

theorem tests_of_medial (hm : Medial C) (hv : Violates S) : CubicTests S C.F := by
  intro hz
  have ha := smooth_add_singular S C.F
  have hb := singular_le_one (S := S) C.noLine
  have hsm : 17 ≤ (smoothSet S C.F).card := by omega
  constructor
  · by_contra! hc
    have he : smoothSet S C.F = S := by
      apply eq_of_subset_of_card_le (smoothSet_subset S C.F)
      rw [card_sdiff_of_subset (smoothSet_subset S C.F)] at hc
      omega
    have hu := smooth_upper_of_medial hm hsm
    rw [he] at hu
    exact hu.not_gt hv
  · exact fun hs => (small_upper_of_medial hm hs).not_gt hv

set_option maxHeartbeats 1200000 in
theorem tested_of_medial (hm : ∀ C, Medial C) (c : System S) (hv : Violates S) : c.Tested := by
  intro p _ T _ F hf hl
  let C : Curve := ⟨F,hf.1,hl⟩
  have ht := tests_of_medial (C := C) (S := S) (hm C) hv
  exact ht

theorem strip_upper_of_medial (hm : ∀ C, Medial C) (c : System S)
    (hn : 1400 ≤ S.card) (hb : c.Budget) (hc : c.Classified) :
    triples S ≤ formula S.card := by
  by_contra! hv
  exact (c.upper hn hb (tested_of_medial hm c hv) hc).not_gt hv

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.smooth_upper_of_medial
#print axioms Orchard.ProjectiveCubic.small_upper_of_medial
#print axioms Orchard.ProjectiveCubic.tests_of_medial
#print axioms Orchard.ProjectiveCubic.strip_upper_of_medial
