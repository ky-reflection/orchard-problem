import Orchard.ArcCompanion
import Orchard.StarProjection

/-!
# Each missing completion uses one pencil of lines

The third smooth point of a chord can be at infinity. Its homogeneous
representative and an exterior original still determine a unique
line. An exact triple on that line has only two ordered smooth pairs.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.ProjectiveCubic

open Restoration RealRows

theorem arc_pencil {C : Curve} (o : Pt C) (hm : Medial C) (S : Finset Point) :
    letI := asGroup o hm
    let W := smoothSet S C.F
    ArcPencil (star o o) (W.image (label o)) (S \ W).card
      (labelledDefects S W (label o)) := by
  let _ := asGroup o hm
  intro W r _
  let L := (twos S W) ∩ ((S \ W).image fun e => Homogeneous.chord e r.rep)
  have hs : W ⊆ S := smoothSet_subset _ _
  have h := group_model o hm S
  have ht : ((offFailures (star o o) (W.image (label o))
        (labelledDefects S W (label o))).filter fun p => arcRefl (star o o) p.1 p.2 = r) ⊆
      (linePairs W L).image fun a => (label o a.1,label o a.2) := by
    intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    obtain ⟨p,hp,q,hq,rfl,hpq,hl,_⟩ := h.failure_exterior hs ha
    refine mem_image.mpr ⟨(p,q), mem_linePairs.mpr ⟨hp,hq,hpq,mem_inter.mpr ⟨hl,?_⟩⟩, rfl⟩
    obtain ⟨E,hE,hi⟩ := twos_witness hs hl
    have hE' := (mem_incidentLines (by decide : 2 ≤ 2)).mp hi
    refine mem_image.mpr ⟨E,hE,?_⟩
    have hline := (triple_star (label o p) (label o q)).line
    change Homogeneous.det (label o p).rep (label o q).rep
      (star (label o p) (label o q)).rep = 0 at hline
    change star o o - (label o p + label o q) = r at he
    rw [completion o hm] at he
    rw [he,label_rep o hp,label_rep o hq] at hline
    exact (Homogeneous.chord_eq r.normal.valid (exterior_independent hE r) hpq hE'.2 hline).symm
  have hl : L.card ≤ (S \ W).card := (card_le_card inter_subset_right).trans card_image_le
  refine ((card_le_card ht).trans card_image_le).trans
    (le_trans (le_of_eq ?_) (Nat.mul_le_mul_left 2 hl))
  rw [card_linePairs W (L := L)
    (fun _ hh => (mem_tripleLines.mp (mem_filter.mp (mem_inter.mp hh).1).1).1), Nat.mul_comm]
  apply sum_const_nat
  intro l hh
  have he := (mem_filter.mp (mem_inter.mp hh).1).2
  rw [inter_eq_right.mpr hs] at he
  rw [he]

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.arc_pencil
