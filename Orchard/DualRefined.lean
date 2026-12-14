import Orchard.DualLoad

/-!
# Counting turns out of good triangles

When a triangle is known to be good, its next side can enter a failed
chamber only along a true exit in the reverse direction.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

def enteringGood (S : Finset Point) (T : Finset (Finset Point)) :=
  (entering S T).filter fun f => Good S f.1

def blockedRefined (S : Finset Point) :=
  let T := enteringGood S (nontriangles S)
  (T ∪ otherSide S T) ∪
    (predecessors S (enteringGood S (failed S 0)) ∪ predecessors S (predecessors S T))

theorem enteringGood_sum (S : Finset Point) (U : Finset (Finset Point)) :
    (enteringGood S U).card ≤ 2 * ∑ B ∈ U, (forward S B 0).card := by
  have hs : enteringGood S U ⊆
      U.biUnion fun B => (forward S B 0).biUnion (arrivals S B) := by
    rintro ⟨A,p,x⟩ h
    obtain ⟨hm,hg⟩ := mem_filter.mp h
    obtain ⟨hf,hb⟩ := mem_filter.mp hm
    obtain ⟨ht,hp,hx,hpx⟩ := mem_flags.mp hf
    refine mem_biUnion.mpr ⟨flip A x,hb,mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨flip_side hx,?_⟩,?_⟩⟩
    · rw [flip_flip]
      exact fun ha => (mem_filter.mp ha).2 hg
    rw [arrivals,flip_flip,ite_eq_left ht]
    exact mem_image.mpr ⟨p,mem_erase.mpr ⟨hpx,hp⟩,rfl⟩
  rw [mul_sum]
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro B _
  rw [mul_comm,← sum_const_nat (s := forward S B 0) (f := fun _ => 2) (fun _ _ => rfl)]
  exact card_biUnion_le.trans (sum_le_sum fun _ hx => arrivals_le (mem_filter.mp hx).1)

theorem enteringGood_le (S : Finset Point) :
    (enteringGood S (failed S 0)).card ≤ 2 * exits S := enteringGood_sum _ _

theorem blocked_by_count (S : Finset Point) {R : ℕ}
    (hr : (enteringGood S (nontriangles S)).card ≤ 2 * R) :
    (blockedRefined S).card ≤ 6 * R + 2 * exits S := by
  let T := enteringGood S (nontriangles S)
  let U := enteringGood S (failed S 0)
  have h₁ : T.card ≤ 2 * R := hr
  have h₂ : U.card ≤ 2 * exits S := enteringGood_le _
  have := otherSide_le S T
  have := predecessors_le S U
  have := predecessors_le S T
  have := predecessors_le S (predecessors S T)
  have := card_union_le T (otherSide S T)
  have := card_union_le (predecessors S U) (predecessors S (predecessors S T))
  have hu : (blockedRefined S).card ≤ (T ∪ otherSide S T).card +
      (predecessors S U ∪ predecessors S (predecessors S T)).card := card_union_le _ _
  omega

theorem blockedRefined_le (S : Finset Point) :
    (blockedRefined S).card ≤ 6 * badCorners S + 2 * exits S :=
  blocked_by_count S ((card_filter_le _ _).trans (entering_le _ _))

end Orchard.Dual

#print axioms Orchard.Dual.enteringGood_le
#print axioms Orchard.Dual.blockedRefined_le
