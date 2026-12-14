import Orchard.DualTouch
import Orchard.DualPending
import Orchard.SideCredit

/-!
# Paying for exits, ordinary corners and surrounded triangles together

The separate allowances are incompatible on some triangles. We
assign one inequality to each broken triangle and then sum.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual

variable {S A : Finset Point}

theorem unit_sum {U V : Finset (Finset Point)} (hu : U ⊆ V) :
    ∑ A ∈ V, unit U A = U.card := by
  unfold unit
  rw [← sum_filter,← card_eq_sum_ones,filter_mem_eq_inter,inter_eq_right.mpr hu]

theorem joint_one (hs : Spans S) (hn : maxLine S + 4 < S.card) (ha : A ∈ broken S 0) :
    20 * unit (innerBad S) A + 8 * (forward S A 0).card + 11 * unit (guarded S) A +
        3 * (touch S A).card ≤
      34 * unit ((innerBad S).filter (NoHigh S)) A +
      34 * unit ((broken S 0).filter fun B => ¬ NoHigh S B) A +
      8 + 6 * unit (pending S) A + 3 * unit (sideDemand S) A := by
  have hi : unit (innerBad S) A ≤ 1 := by unfold unit; split <;> decide
  have he := one_exit ha
  have ht := touch_two (A := A) hs hn
  have hg : 11 * unit (guarded S) A + 3 * (touch S A).card ≤ 14 := by
    by_cases h : A ∈ guarded S
    · have := guarded_touch hs hn h
      rw [unit,ite_eq_left h]
      omega
    rw [unit,ite_eq_right h]
    omega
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
    have h₀ : unit (guarded S) A = 0 := ite_eq_right hb
    by_cases hf : (forward S A 0).Nonempty
    · have hd : A ∈ sideDemand S :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,hb⟩,hh⟩,hf⟩
      have : unit (sideDemand S) A = 1 := ite_eq_left hd
      have := exit_touch ha hf
      omega
    rw [not_nonempty_iff_eq_empty.mp hf,card_empty]
    omega
  have hc : A ∈ (broken S 0).filter (fun B => ¬ NoHigh S B) := mem_filter.mpr ⟨ha,hh⟩
  have : unit ((broken S 0).filter fun B => ¬ NoHigh S B) A = 1 := ite_eq_left hc
  omega

theorem joint_price (hs : Spans S) (hn : maxLine S + 4 < S.card) :
    20 * (innerBad S).card + 8 * exits S ≤ 28 * (ordinaryLines S).card +
      136 * highMass S + 8 * (broken S 0).card + 8 * freeSides S +
      6 * (pending S).card + 3 * (sideDemand S).card := by
  have hi : innerBad S ⊆ broken S 0 := filter_subset _ _
  have hc : (innerBad S).filter (NoHigh S) ⊆ broken S 0 := (filter_subset _ _).trans hi
  have hh : (broken S 0).filter (fun A => ¬ NoHigh S A) ⊆ broken S 0 := filter_subset _ _
  have hp : pending S ⊆ broken S 0 :=
    (filter_subset _ _).trans (sdiff_subset.trans (guarded_subset S))
  have hd : sideDemand S ⊆ broken S 0 :=
    (filter_subset _ _).trans ((filter_subset _ _).trans sdiff_subset)
  have hx := sum_le_sum (s := broken S 0) fun _ => joint_one hs hn
  simp only [sum_add_distrib,← mul_sum,unit_sum hi,unit_sum hc,unit_sum hh,unit_sum hp,
    unit_sum hd,unit_sum (guarded_subset S),sum_const,smul_eq_mul] at hx
  have := beside_total hs hn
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

#print axioms Orchard.Dual.joint_one
#print axioms Orchard.Dual.joint_price
