import Orchard.RunPartition
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Retaining credits for short intervals

Every good interval costs at most eight. A short one can be paid for
by listing its partners directly. A nonnegative weight on directions
can therefore be deducted whenever the weights in every good interval
fit into the remaining allowance there.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows

variable {S : Finset Point} {p : Point} {m : ℕ}
  {f : ℕ → Finset Point} {E : ℕ → Prop} {W : ℕ → ℕ}

def CreditFits (m : ℕ) (E : ℕ → Prop) (f : ℕ → Finset Point) (W : ℕ → ℕ) : Prop :=
  ∀ a b : ℕ, b ≤ m → (∀ i, a ≤ i → i+1 < b → E i) →
    (∑ i ∈ Ico a b, W i) + (if a+5 ≤ b then 8 else ∑ i ∈ Ico a b, (f i).card) ≤ 8

private def cuts (E : ℕ → Prop) (a b : ℕ) : ℕ :=
  ∑ i ∈ Ico a (b-1), if ¬ E i then 1 else 0

private theorem cuts_at {a i b : ℕ} (hai : a ≤ i) (hib : i+1 < b) (hn : ¬ E i) :
    cuts E a b = cuts E a (i+1) + 1 + cuts E (i+1) b := by
  let F := fun j => if ¬ E j then 1 else (0 : ℕ)
  have he := sum_Ico_consecutive F (show a ≤ i+1 by omega) (show i+1 ≤ b-1 by omega)
  rw [sum_Ico_succ_top hai] at he
  have hi : F i = 1 := ite_eq_left hn
  rw [hi] at he
  exact he.symm

private theorem split_credit {R : Run → Prop} (hc : CreditFits m E f W)
    (hrun : ∀ a b : ℕ, a+5 ≤ b → b ≤ m → (∀ i, a ≤ i → i+1 < b → E i) →
      ∃ d : Run, R d ∧ ∀ i, a ≤ i → i < b → f i ⊆ d.partners)
    (a b : ℕ) (hb : b ≤ m) :
    ∃ (L : List Run) (P : Finset Point), (∀ d ∈ L, R d) ∧
      (∀ i, a ≤ i → i < b → f i ⊆ P ∪ System.union (L.map Run.partners)) ∧
      8*L.length + P.card + (∑ i ∈ Ico a b, W i) ≤ 8*(cuts E a b+1) := by
  by_cases h : ∀ i, a ≤ i → i+1 < b → E i
  · have hc' := hc a b hb h
    by_cases hlong : a+5 ≤ b
    · obtain ⟨d,hd,hcov⟩ := hrun a b hlong hb h
      refine ⟨[d],∅,by simpa using hd,?_,?_⟩
      · intro i hi hj
        simpa [System.union] using hcov i hi hj
      · rw [ite_eq_left hlong] at hc'
        simp only [List.length_cons,List.length_nil,card_empty]
        omega
    · refine ⟨[],(Ico a b).biUnion f,by simp,?_,?_⟩
      · intro i hi hj t ht
        exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_Ico.mpr ⟨hi,hj⟩,ht⟩)
      · rw [ite_eq_right hlong] at hc'
        have hu : ((Ico a b).biUnion f).card ≤ ∑ i ∈ Ico a b, (f i).card :=
          card_biUnion_le
        simp only [List.length_nil]
        omega
  · push Not at h
    obtain ⟨i,hai,hib,hn⟩ := h
    obtain ⟨X,P,hX,hP,hx⟩ := split_credit hc hrun a (i+1) (by omega)
    obtain ⟨Y,Q,hY,hQ,hy⟩ := split_credit hc hrun (i+1) b hb
    refine ⟨X ++ Y,P ∪ Q,?_,?_,?_⟩
    · intro d hd
      exact (List.mem_append.mp hd).elim (hX d) (hY d)
    · intro j hj hj'
      rw [List.map_append,System.union_append]
      rcases lt_or_ge j (i+1) with ht | ht
      · exact (hP j hj ht).trans (union_subset_union subset_union_left subset_union_left)
      · exact (hQ j ht hj').trans (union_subset_union subset_union_right subset_union_right)
    · rw [List.length_append,cuts_at hai hib hn,
        ← sum_Ico_consecutive W (show a ≤ i+1 by omega) (show i+1 ≤ b by omega)]
      have := card_union_le P Q
      omega
termination_by b - a
decreasing_by all_goals omega

theorem partition_credit_for {R : Run → Prop} (hp : p ∈ S) (hc : CreditFits m E f W)
    (hcover : ∀ q ∈ S.erase p, line p q ∈ tripleLines S → ∃ i, i < m ∧ q ∈ f i)
    (hrun : ∀ a b : ℕ, a+5 ≤ b → b ≤ m → (∀ i, a ≤ i → i+1 < b → E i) →
      ∃ d : Run, R d ∧ ∀ i, a ≤ i → i < b → f i ⊆ d.partners) :
    ∃ L : List Run, (∀ d ∈ L, R d) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card +
        (∑ i ∈ range m, W i) ≤ 8*(gapCost m E+1)+defectDegree S p := by
  obtain ⟨L,P,hL,hP,hl⟩ := split_credit hc hrun 0 m le_rfl
  refine ⟨L,hL,?_⟩
  have hs : S.erase p \ System.union (L.map Run.partners) ⊆ P ∪ defectNeighbors S p := by
    intro q hq
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hq
    apply mem_union.mpr
    by_cases ht : line p q ∈ tripleLines S
    · obtain ⟨i,hi,hf⟩ := hcover q hm ht
      exact Or.inl ((mem_union.mp (hP i (Nat.zero_le _) hi hf)).resolve_right hn)
    · obtain ⟨hne,hq'⟩ := mem_erase.mp hm
      refine Or.inr ((mem_defectNeighbors hp).mpr
        (mem_defectPairs.mpr ⟨hp,hq',hne.symm,?_⟩))
      exact fun he => ht (mem_tripleLines.mpr ⟨⟨p,q,hne.symm,rfl⟩,he⟩)
  have hu := (card_le_card hs).trans (card_union_le _ _)
  have he : cuts E 0 m = gapCost m E := by
    rw [cuts,Nat.Ico_zero_eq_range,gapCost,card_eq_sum_ones,sum_filter]
  rw [Nat.Ico_zero_eq_range,he] at hl
  unfold defectDegree
  omega

theorem partition_credit (hp : p ∈ S) (hc : CreditFits m E f W)
    (hcover : ∀ q ∈ S.erase p, line p q ∈ tripleLines S → ∃ i, i < m ∧ q ∈ f i)
    (hrun : ∀ a b : ℕ, a+5 ≤ b → b ≤ m → (∀ i, a ≤ i → i+1 < b → E i) →
      ∃ d : Run, d.Valid S p ∧ ∀ i, a ≤ i → i < b → f i ⊆ d.partners) :
    ∃ L : List Run, (∀ d ∈ L, d.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card +
        (∑ i ∈ range m, W i) ≤ 8*(gapCost m E+1)+defectDegree S p :=
  partition_credit_for (R := fun d => d.Valid S p) hp hc hcover hrun

end Orchard.RealRows

#print axioms Orchard.RealRows.partition_credit
