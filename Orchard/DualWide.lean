import Orchard.DualJoint

/-!
# Reserving the extra Melchior error of a face with at least five sides

A triangular neighbour can be recovered from the face and a side.
The bound applies simultaneously to all such neighbours.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

def wide (S : Finset Point) :=
  (chambers S).filter fun A => 5 ≤ (sides S A).card

def wideBank (S : Finset Point) :=
  (broken S 0).filter fun A => ∃ p ∈ sides S A, 5 ≤ (sides S (flip A p)).card

theorem wide_sum (S : Finset Point) :
    2 * badCorners S + (∑ A ∈ wide S, (sides S A).card) ≤ 8 * excess S := by
  rw [badCorners,nontriangles,wide,sum_filter,sum_filter,excess,mul_sum,mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro A _
  split_ifs <;> omega

theorem wide_bound (hs : Spans S) :
    2 * badCorners S + (wideBank S).card + 48 + 16 * lineExcess S ≤
      16 * (ordinaryLines S).card := by
  have h : wideBank S ⊆ (wide S).biUnion fun A => (sides S A).image (flip A) := by
    intro A ha
    obtain ⟨_,p,hp,hh⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨flip A p,mem_filter.mpr ⟨flip_chamber hp,hh⟩,
      mem_image.mpr ⟨p,flip_side hp,flip_flip A p⟩⟩
  have hl : (wideBank S).card ≤ ∑ A ∈ wide S, (sides S A).card :=
    (card_le_card h).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  have := wide_sum S
  have := melchior hs
  omega

end Orchard.Dual

#print axioms Orchard.Dual.wide_bound
