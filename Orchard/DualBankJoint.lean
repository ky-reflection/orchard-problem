import Orchard.DualBankWeight

/-!
# The common account for ordinary sides and large faces
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

variable {S A : Finset Point}

theorem bank_non_guarded (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (_ha : A ∈ broken S 0) (hg : A ∉ guarded S) :
    (touch S A).card * bankRate S A ≤ 8 := by
  have ht := touch_two (A := A) hs hn
  rw [bankRate,ite_eq_right hg]
  split_ifs <;> omega

theorem bank_small (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (ha : A ∈ broken S 0) : (touch S A).card * bankRate S A ≤ 17 := by
  by_cases hg : A ∈ guarded S
  · have := guarded_touch hs hn hg
    rw [bankRate,ite_eq_left hg]
    omega
  have := bank_non_guarded hs hn ha hg
  omega

theorem bank_one (hs : Spans S) (hn : maxLine S + 4 < S.card) (ha : A ∈ broken S 0) :
    20 * unit (innerBad S) A + 8 * (forward S A 0).card + (touch S A).card * bankRate S A ≤
      37 * unit ((innerBad S).filter (NoHigh S)) A +
      37 * unit ((broken S 0).filter fun B => ¬ NoHigh S B) A +
      8 + 9 * unit (pending S) A + 2 * unit (sideDemand S) A +
      2 * unit (hotSide S) A + 2 * unit (wideBank S) A := by
  have hi : unit (innerBad S) A ≤ 1 := by unfold unit; split <;> decide
  have he := one_exit ha
  have hg := bank_small hs hn ha
  by_cases hh : NoHigh S A
  · by_cases ha' : A ∈ innerBad S
    · have hc : A ∈ (innerBad S).filter (NoHigh S) := mem_filter.mpr ⟨ha',hh⟩
      have : unit ((innerBad S).filter (NoHigh S)) A = 1 := ite_eq_left hc
      omega
    have hz : unit (innerBad S) A = 0 := ite_eq_right ha'
    by_cases hb : A ∈ guarded S
    · have hp : A ∈ pending S := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,ha'⟩,hh⟩
      have : unit (pending S) A = 1 := ite_eq_left hp
      have hem : ¬ (forward S A 0).Nonempty := fun h =>
        ha' (mem_filter.mpr ⟨ha,guarded_exit hb h⟩)
      rw [not_nonempty_iff_eq_empty.mp hem,card_empty]
      omega
    have hb' := bank_non_guarded hs hn ha hb
    by_cases hf : (forward S A 0).Nonempty
    · have hd : A ∈ sideDemand S :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,hb⟩,hh⟩,hf⟩
      have : unit (sideDemand S) A = 1 := ite_eq_left hd
      have ht := exit_touch ha hf
      have hcost : (touch S A).card * bankRate S A ≤
          2 + 2 * unit (hotSide S) A + 2 * unit (wideBank S) A := by
        rw [bankRate,ite_eq_right hb,ite_eq_left hf]
        unfold unit
        split_ifs <;> first | omega | tauto
      omega
    rw [not_nonempty_iff_eq_empty.mp hf,card_empty]
    omega
  have hc : A ∈ (broken S 0).filter (fun B => ¬ NoHigh S B) := mem_filter.mpr ⟨ha,hh⟩
  have : unit ((broken S 0).filter fun B => ¬ NoHigh S B) A = 1 := ite_eq_left hc
  omega

theorem bank_joint (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    20 * (innerBad S).card + 8 * exits S ≤ 24 * (ordinaryLines S).card +
      148 * highMass S + 8 * (broken S 0).card + 8 * freeSides S +
      9 * (pending S).card + 2 * (sideDemand S).card + 2 * (hotSide S).card +
      2 * (wideBank S).card := by
  have hi : innerBad S ⊆ broken S 0 := filter_subset _ _
  have hc : (innerBad S).filter (NoHigh S) ⊆ broken S 0 := (filter_subset _ _).trans hi
  have hh : (broken S 0).filter (fun A => ¬ NoHigh S A) ⊆ broken S 0 := filter_subset _ _
  have hp : pending S ⊆ broken S 0 :=
    (filter_subset _ _).trans (sdiff_subset.trans (guarded_subset S))
  have hd : sideDemand S ⊆ broken S 0 :=
    (filter_subset _ _).trans ((filter_subset _ _).trans sdiff_subset)
  have ht' : hotSide S ⊆ broken S 0 := (filter_subset _ _).trans hd
  have hw : wideBank S ⊆ broken S 0 := filter_subset _ _
  have hx := sum_le_sum (s := broken S 0) fun _ => bank_one hs hn
  simp only [sum_add_distrib,← mul_sum,unit_sum hi,unit_sum hc,unit_sum hh,unit_sum hp,
    unit_sum hd,unit_sum ht',unit_sum hw,sum_const,smul_eq_mul] at hx
  have := bank_incidence hs hn
  have := high_broken S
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
  unfold exits freeSides broken at *
  omega

end Orchard.Dual

#print axioms Orchard.Dual.bank_small
#print axioms Orchard.Dual.bank_one
#print axioms Orchard.Dual.bank_joint
