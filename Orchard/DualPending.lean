import Orchard.GuardedCredit
import Orchard.GuardUpper

/-!
# Using isolated columns in the price of the ordinary crossing

The surrounded count and the count flanked on the two ordinary
sides are per ordinary intersection. Rounding their weighted bound
before summing permits three units of credit per flanked triangle
with a nontriangular neighbour opposite its ordinary corner.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

variable {S : Finset Point} {l : Set Point}

theorem surrounded_guarded (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hl : l ∈ ordinaryLines S) : atOrdinary S l ⊆ guardedAt S l := by
  intro A ha
  obtain ⟨hfirst,p,hp,q,hq,hpq,rfl⟩ := mem_filter.mp ha
  obtain ⟨hinner,hsmall⟩ := mem_filter.mp hfirst
  obtain ⟨hbad,hall⟩ := mem_filter.mp hinner
  have ht := (mem_filter.mp hbad).2
  have hc : A ∈ corners S p q := mem_filter.mpr ⟨ht.1,ht,hp,hq⟩
  have hi : A ∈ interiorCorners S p q := mem_filter.mpr ⟨hc,hall,hsmall⟩
  have ho := corner_pair (sides_subset _ _ hp) (sides_subset _ _ hq) hpq
    (mem_ordinaryLines.mp hl).2.le
  exact mem_filter.mpr ⟨hbad,p,q,hpq,rfl,mem_filter.mpr ⟨hc,(interior_wing hs hn hpq ho hi).2⟩⟩

theorem pending_price (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (hl : l ∈ ordinaryLines S) :
    17 * (atOrdinary S l).card ≤ 20 + 7 * (guardedAt S l).card := by
  have := guarded_price hs hn hl
  have := card_le_card (surrounded_guarded hs hn hl)
  by_cases he : (atOrdinary S l).card ≤ 2 <;> omega

theorem high_broken (S : Finset Point) :
    ((broken S 0).filter (fun A => ¬ NoHigh S A)).card ≤ 4 * highMass S := by
  let U := (broken S 0).filter (fun A => ¬ NoHigh S A)
  have hsub : U ⊆ broken S 0 :=
    filter_subset _ _
  have hh : U.card * 2 ≤ 8 * highMass S := by
    rw [← sum_const_nat (s := U) (f := fun _ => 2) (fun _ _ => rfl),highMass,mul_sum]
    apply le_trans (sum_le_sum fun _ ha => high_two (hsub ha) (mem_filter.mp ha).2)
    rw [sum_comm]
    apply sum_le_sum
    intro l hl
    apply le_trans _ (atCount_le (mem_filter.mp hl).1)
    exact sum_le_sum_of_subset hsub
  change U.card ≤ _
  omega

theorem pending_split (S : Finset Point) :
    (guarded S).card + ((innerBad S).filter (fun A => ¬NoHigh S A)).card ≤
      (innerBad S).card + (pending S).card + 4 * highMass S := by
  let V := (guarded S \ innerBad S).filter fun A => ¬NoHigh S A
  let W := (innerBad S).filter fun A => ¬NoHigh S A
  have hh : V ∪ W ⊆ (broken S 0).filter (fun A => ¬NoHigh S A) := by
    intro A ha
    rcases mem_union.mp ha with hv | hw
    · obtain ⟨h,h'⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨guarded_subset S (mem_sdiff.mp h).1,h'⟩
    · obtain ⟨h,h'⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,h'⟩
  have hd : Disjoint V W := by
    apply disjoint_left.mpr
    intro A ha hb
    exact (mem_sdiff.mp (mem_filter.mp ha).1).2 (mem_filter.mp hb).1
  have hv := (card_le_card hh).trans (high_broken S)
  rw [card_union_of_disjoint hd] at hv
  have he : (pending S).card + V.card = (guarded S \ innerBad S).card :=
    card_filter_add_card_filter_not _
  have ha := card_sdiff_add_card_inter (guarded S) (innerBad S)
  have hb := card_le_card (inter_subset_right (s₁ := guarded S) (s₂ := innerBad S))
  change (guarded S).card + W.card ≤ _
  omega

theorem pending_weight (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    14 * (innerBad S).card ≤ 20 * (ordinaryLines S).card + 4 * (guarded S).card +
      3 * (pending S).card + 68 * highMass S := by
  have hu : (innerBad S).filter (NoHigh S) ⊆
      (ordinaryLines S).biUnion (atOrdinary S) := by
    intro A ha
    obtain ⟨hm,hsmall⟩ := mem_filter.mp ha
    obtain ⟨h,ht⟩ := mem_filter.mp (mem_filter.mp hm).1
    have hg : ¬ Good S A := (mem_filter.mp h).2
    unfold Good at hg
    push Not at hg
    obtain ⟨p,hp,q,hq,hpq,hbad⟩ := hg ht
    have := hsmall _ hp _ hq hpq
    have he := corner_pair (sides_subset _ _ hp) (sides_subset _ _ hq) hpq (by omega)
    exact mem_biUnion.mpr ⟨line p q,mem_ordinaryLines.mpr ⟨⟨p,q,hpq,rfl⟩,by simp [he,hpq]⟩,
      mem_filter.mpr ⟨ha,p,hp,q,hq,hpq,rfl⟩⟩
  have hb := (card_le_card hu).trans card_biUnion_le
  have hh := sum_le_sum (s := ordinaryLines S) fun _ => pending_price hs hn
  rw [← mul_sum,sum_add_distrib,← mul_sum,← guarded_card hs hn,
    sum_const,smul_eq_mul] at hh
  have hq := pending_split S
  have hk := high_inner S
  have hh' : ((innerBad S).filter (NoHigh S)).card +
      ((innerBad S).filter (fun A => ¬NoHigh S A)).card = (innerBad S).card :=
    card_filter_add_card_filter_not _
  omega

theorem pending_sum (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    (∑ p ∈ S, nextLoadAt S p) + 2 * (discarded S).card ≤
      12 * badCorners S + 20 * (ordinaryLines S).card + 68 * highMass S +
        3 * (pending S).card := by
  have := next_total hs
  have := exit_credit hs
  have := free_with_broken hs
  have := pending_weight hs hn
  omega

theorem high_excess (S : Finset Point) : highMass S ≤ 4 * lineExcess S := by
  rw [highMass,lineExcess,mul_sum]
  apply sum_le_sum
  intro l hl
  have := (mem_highLines.mp hl).2
  omega

end Orchard.Dual

#print axioms Orchard.Dual.high_excess

#print axioms Orchard.Dual.pending_price
#print axioms Orchard.Dual.pending_weight
#print axioms Orchard.Dual.pending_sum
