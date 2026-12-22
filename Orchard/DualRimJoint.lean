import Orchard.DualRimWeight

/-!
# Charging the second missing side and the regular endpoints together
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

variable {S A : Finset Point}

theorem rim_non_guarded (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (_ha : A ∈ broken S 0) (hg : A ∉ guarded S) :
    (touch S A).card * rimRate S A ≤ 12 := by
  have ht := touch_two (A := A) hs hn
  rw [rimRate,ite_eq_right hg]
  split_ifs <;> omega

theorem rim_small (hs : Spans S) (hn : maxLine S + 4 < S.card)
    (ha : A ∈ broken S 0) : (touch S A).card * rimRate S A ≤ 17 := by
  by_cases hg : A ∈ guarded S
  · have := guarded_touch hs hn hg
    rw [rimRate,ite_eq_left hg]
    omega
  have := rim_non_guarded hs hn ha hg
  omega

theorem rim_one (hs : Spans S) (hn : maxLine S + 4 < S.card) (ha : A ∈ broken S 0) :
    20 * unit (innerBad S) A + 8 * (forward S A 0).card + (touch S A).card * rimRate S A ≤
      37 * unit ((innerBad S).filter (NoHigh S)) A +
      37 * unit ((broken S 0).filter fun B => ¬ NoHigh S B) A +
      8 + 9 * unit (pending S) A + 4 * unit (multiple S) A +
      6 * unit (hotRegular S) A + 6 * unit (wideBank S) A := by
  have hi : unit (innerBad S) A ≤ 1 := by unfold unit; split <;> decide
  have he := one_exit ha
  have hg := rim_small hs hn ha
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
    have hb' := rim_non_guarded hs hn ha hb
    by_cases hf : (forward S A 0).Nonempty
    · have ht := exit_touch ha hf
      have hcost : (touch S A).card * rimRate S A ≤
          6 * unit (hotRegular S) A + 6 * unit (wideBank S) A := by
        rw [rimRate,ite_eq_right hb,ite_eq_left hf]
        unfold unit
        split_ifs <;> first | omega | tauto
      omega
    have hc : (touch S A).card * rimRate S A ≤ 8 + 4 * unit (multiple S) A := by
      have := touch_two (A := A) hs hn
      rw [rimRate,ite_eq_right hb,ite_eq_right hf]
      simp only [hh,not_true_eq_false,or_false,unit]
      split_ifs <;> omega
    rw [not_nonempty_iff_eq_empty.mp hf,card_empty]
    omega
  have hc : A ∈ (broken S 0).filter (fun B => ¬ NoHigh S B) := mem_filter.mpr ⟨ha,hh⟩
  have : unit ((broken S 0).filter fun B => ¬ NoHigh S B) A = 1 := ite_eq_left hc
  omega

theorem rim_joint (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    20 * (innerBad S).card + 8 * exits S ≤ 16 * (ordinaryLines S).card +
      148 * highMass S + 8 * (broken S 0).card + 8 * freeSides S +
      9 * (pending S).card + 4 * (multiple S).card + 6 * (hotRegular S).card +
      6 * (wideBank S).card := by
  have hi : innerBad S ⊆ broken S 0 := filter_subset _ _
  have hc : (innerBad S).filter (NoHigh S) ⊆ broken S 0 := (filter_subset _ _).trans hi
  have hh : (broken S 0).filter (fun A => ¬ NoHigh S A) ⊆ broken S 0 := filter_subset _ _
  have hp : pending S ⊆ broken S 0 :=
    (filter_subset _ _).trans (sdiff_subset.trans (guarded_subset S))
  have hd : sideDemand S ⊆ broken S 0 :=
    (filter_subset _ _).trans ((filter_subset _ _).trans sdiff_subset)
  have ht' : hotRegular S ⊆ broken S 0 := (filter_subset _ _).trans hd
  have hm : multiple S ⊆ broken S 0 := filter_subset _ _
  have hw : wideBank S ⊆ broken S 0 := filter_subset _ _
  have hx := sum_le_sum (s := broken S 0) fun _ => rim_one hs hn
  simp only [sum_add_distrib,← mul_sum,unit_sum hi,unit_sum hc,unit_sum hh,unit_sum hp,
    unit_sum hm,unit_sum ht',unit_sum hw,sum_const,smul_eq_mul] at hx
  have := rim_incidence hs hn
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

#print axioms Orchard.Dual.rim_small
#print axioms Orchard.Dual.rim_one
#print axioms Orchard.Dual.rim_joint
