import Orchard.DualInterior
import Orchard.DualLoad

/-!
# Sharing the nontriangular boundary with failed triangles

Each broken triangle without three triangular neighbours is across
a side of a nontriangle where no good triangle can enter.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

variable {S A : Finset Point}

def freeSides (S : Finset Point) : ℕ :=
  ∑ A ∈ nontriangles S, (forward S A 0).card

theorem exits_parts (hs : Spans S) : exits S ≤ freeSides S + (broken S 0).card := by
  have he : (failed S 0).filter (fun A => ¬ Tri S A) = nontriangles S := by
    ext A
    simp only [failed,nontriangles,mem_filter]
    constructor
    · rintro ⟨⟨ha,_⟩,hn⟩
      have h := hs.sides ha
      exact ⟨ha,by_contra fun hc => hn ⟨ha,by omega⟩⟩
    · rintro ⟨ha,h⟩
      have hn : ¬ Tri S A := fun ht => by have := ht.2; omega
      exact ⟨⟨ha,fun h => hn h.tri⟩,hn⟩
  have ht := sum_filter_add_sum_filter_not (failed S 0) (Tri S)
    (fun A => (forward S A 0).card)
  rw [he] at ht
  have hu : ∑ A ∈ broken S 0, (forward S A 0).card ≤ (broken S 0).card := by
    conv => rhs; rw [card_eq_sum_ones]
    exact sum_le_sum fun _ => one_exit
  unfold exits freeSides broken at *
  omega

theorem free_with_broken (hs : Spans S) :
    freeSides S + (broken S 0).card ≤ badCorners S + (innerBad S).card := by
  let T := fun B => sides S B \ forward S B 0
  have hu : (broken S 0).filter (fun A => ¬ Surrounded S A) ⊆
      (nontriangles S).biUnion fun B => (T B).image (flip B) := by
    intro A ha
    obtain ⟨ha,hn⟩ := mem_filter.mp ha
    unfold Surrounded at hn
    push Not at hn
    obtain ⟨p,hp,hf⟩ := hn
    have hm := flip_chamber hp
    have h := hs.sides hm
    have hc : 4 ≤ (sides S (flip A p)).card := by
      by_contra h'
      exact hf ⟨hm,by omega⟩
    refine mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hm,hc⟩,
      mem_image.mpr ⟨p,mem_sdiff.mpr ⟨flip_side hp,?_⟩,flip_flip A p⟩⟩
    intro hh
    have h' := (mem_filter.mp hh).2
    rw [flip_flip] at h'
    exact h' (mem_filter.mp ha).1
  have he : ((broken S 0).filter (fun A => ¬ Surrounded S A)).card ≤
      ∑ B ∈ nontriangles S, (T B).card :=
    (card_le_card hu).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  have hsum : freeSides S + ∑ B ∈ nontriangles S, (T B).card = badCorners S := by
    rw [freeSides,← sum_add_distrib,badCorners]
    apply sum_congr rfl
    intro B _
    rw [add_comm]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [← card_filter_add_card_filter_not (Surrounded S)]
  unfold innerBad
  omega

theorem free_bound (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    freeSides S + (broken S 0).card ≤
      badCorners S + 4 * (ordinaryLines S).card + 4 * highMass S := by
  have := free_with_broken hs
  have := inner_le hs hn
  omega

end Orchard.Dual

#print axioms Orchard.Dual.exits_parts
#print axioms Orchard.Dual.free_with_broken
#print axioms Orchard.Dual.free_bound
