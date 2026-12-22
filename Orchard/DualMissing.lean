import Orchard.DualBankJoint
import Orchard.RegularCredit

/-!
# Counting every side where a broken triangle meets a nontriangle

We keep the side as part of the record when crossing it. A second
such side consumes a separate unit of the nontriangular perimeter.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

variable {S A : Finset Point}

def missingSides (S A : Finset Point) :=
  (sides S A).filter fun p => ¬ Tri S (flip A p)

def multiple (S : Finset Point) :=
  (broken S 0).filter fun A => 2 ≤ (missingSides S A).card

theorem missing_bound (ha : A ∈ broken S 0) :
    1 + unit (multiple S) A ≤ (missingSides S A).card + unit (innerBad S) A := by
  by_cases h : 2 ≤ (missingSides S A).card
  · unfold unit
    split_ifs <;> omega
  have hn : unit (multiple S) A = 0 :=
    ite_eq_right (show A ∉ multiple S from fun hc => h (mem_filter.mp hc).2)
  rw [hn]
  by_cases h' : 0 < (missingSides S A).card
  · omega
  have hi : A ∈ innerBad S := by
    refine mem_filter.mpr ⟨ha,fun p hp => ?_⟩
    by_contra hx
    exact h' (card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hx⟩⟩)
  rw [show unit (innerBad S) A = 1 from ite_eq_left hi]
  omega

theorem missing_sum (hs : Spans S) :
    freeSides S + (∑ A ∈ broken S 0, (missingSides S A).card) ≤ badCorners S := by
  let T := fun B => sides S B \ forward S B 0
  have hi : ((broken S 0).sigma (fun A => missingSides S A)).card ≤
      ((nontriangles S).sigma T).card := by
    let change : (Σ _ : Finset Point, Point) → (Σ _ : Finset Point, Point) :=
      fun z => ⟨flip z.1 z.2,z.2⟩
    have hchange : Function.Involutive change := by
      rintro ⟨A,p⟩
      simp [change]
    refine card_le_card_of_injOn change ?_ hchange.injective.injOn
    rintro ⟨A,p⟩ h
    obtain ⟨ha,hp⟩ := mem_sigma.mp h
    change p ∈ missingSides S A at hp
    obtain ⟨hp,hf⟩ := mem_filter.mp hp
    have hm := flip_chamber hp
    have h := hs.sides hm
    have hc : 4 ≤ (sides S (flip A p)).card := by
      by_contra h'
      exact hf ⟨hm,by omega⟩
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨hm,hc⟩,mem_sdiff.mpr ⟨flip_side hp,?_⟩⟩
    intro hh
    have h' : flip (flip A p) p ∉ failed S 0 := (mem_filter.mp hh).2
    rw [flip_flip] at h'
    exact h' (mem_filter.mp ha).1
  rw [card_sigma,card_sigma] at hi
  have he : freeSides S + ∑ B ∈ nontriangles S, (T B).card = badCorners S := by
    rw [freeSides,← sum_add_distrib,badCorners]
    apply sum_congr rfl
    intro B _
    rw [add_comm]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

theorem free_multiple (hs : Spans S) :
    freeSides S + (broken S 0).card + (multiple S).card ≤
      badCorners S + (innerBad S).card := by
  have hs' := missing_sum hs
  have hi : innerBad S ⊆ broken S 0 := filter_subset _ _
  have hm : multiple S ⊆ broken S 0 := filter_subset _ _
  have hx := sum_le_sum (s := broken S 0) fun _ => missing_bound
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,
    unit_sum hm,unit_sum hi] at hx
  omega

end Orchard.Dual

#print axioms Orchard.Dual.missing_sum
#print axioms Orchard.Dual.free_multiple
