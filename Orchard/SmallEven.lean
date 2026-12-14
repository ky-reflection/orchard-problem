import Orchard.SmallBounds

/-!
# A leaf edge at both candidate counts for 18 and 20

These reductions start at arbitrary real point sets. High lines are
excluded by local degree parity before the defect graph is identified
with the ordinary graph.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard
variable {S : Finset Point} {p q : Point}

theorem defects_eq_ordinary (hh : highLines S = ∅) :
    defects S = (ordinaryLines S).card := by
  have he : ∀ l ∈ lines S, (pointsOn S l).card < 4 := by
    intro l hl
    by_contra! h
    have hm : l ∈ highLines S := mem_filter.mpr ⟨hl, h⟩
    simp [hh] at hm
  have h₄ : linesOfSize S 4 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro l hl
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hl
    exact (he l h₁).ne h₂
  have h₅ : (lines S).filter (fun l => 5 ≤ (pointsOn S l).card) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro l hl
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hl
    have := he l h₁
    omega
  simp [defects, richCost, h₄, h₅]

theorem ordinary_degree_eq (hp : p ∈ S) (hh : highLines S = ∅) :
    (incidentLines S p 2).card = defectDegree S p := by
  have := incident_partition hp
  have := incident_partition_no_high hp hh
  omega

theorem defect_ordinary (hpq : (p,q) ∈ defectPairs S) (hh : highLines S = ∅) :
    line p q ∈ ordinaryLines S := by
  have hp := (mem_defectPairs.mp hpq).1
  change p ∈ S at hp
  have hq := (mem_defectNeighbors hp).mpr hpq
  rw [defectNeighbors_eq_ordinary hp hh] at hq
  exact (mem_filter.mp hq).2

/-- The number of leaf vertices minus the total number of defects is
a lower bound for the number of internal leaf edges. -/
theorem leaf_edge_count (S : Finset Point) :
    (leaves S).card ≤ internalDefects S (leaves S) + defects S := by
  have hs : leaves S ⊆ S := filter_subset _ _
  have hl : ∑ p ∈ leaves S, defectDegree S p = (leaves S).card * 1 :=
    sum_const_nat fun _ hp => (mem_filter.mp hp).2
  rw [sum_degree_cut hs] at hl
  have := defects_cut hs
  omega

theorem exists_leaf_pair (hh : highLines S = ∅) (hl : defects S < (leaves S).card) :
    ∃ p ∈ leaves S, ∃ q ∈ leaves S, p ≠ q ∧ line p q ∈ ordinaryLines S := by
  have hpos : 0 < (defectBlock S (leaves S) (leaves S)).card := by
    rw [card_defectBlock_self]
    have := leaf_edge_count S
    omega
  obtain ⟨⟨p,q⟩, h⟩ := card_pos.mp hpos
  obtain ⟨hpq, hp, hq⟩ := mem_defectBlock.mp h
  exact ⟨p, hp, q, hq, (mem_defectPairs.mp hpq).2.2.1, defect_ordinary hpq hh⟩

theorem even_degree_cap (hn : S.card % 2 = 0) (hp : p ∈ S) :
    defectDegree S p + S.card ≤ 2 * defects S + 1 := by
  have h : ∑ _ ∈ S.erase p, 1 ≤ ∑ q ∈ S.erase p, defectDegree S q :=
    sum_le_sum fun _ hq => degree_pos_of_even (mem_erase.mp hq).2 hn
  have he := sum_erase_add _ (defectDegree S) hp
  rw [sum_defectDegree] at he
  rw [sum_const, smul_eq_mul] at h
  have := card_erase_add_one hp
  omega

namespace Small

/-- The common input of the eight-row and nine-row reductions. -/
structure Paired (S : Finset Point) : Prop where
  small : highLines S = ∅
  ordinary : (ordinaryLines S).card = defects S
  many : S.card ≤ (leaves S).card + 3
  cap : ∀ p ∈ S, (incidentLines S p 2).card ≤ 7
  pair : ∃ p ∈ leaves S, ∃ q ∈ leaves S, p ≠ q ∧ line p q ∈ ordinaryLines S

theorem paired_of_surplus (hn : S.card % 2 = 0) (hs : 13 ≤ S.card)
    (he : 2 * defects S ≤ S.card + 6) : Paired S := by
  have hh := even_no_high hn he
  have hl := even_degree_bound hn
  have hcard := card_sdiff_add_card_eq_card (show leaves S ⊆ S from filter_subset _ _)
  refine ⟨hh, (defects_eq_ordinary hh).symm, by omega, ?_, exists_leaf_pair hh (by omega)⟩
  intro p hp
  rw [ordinary_degree_eq hp hh]
  have := even_degree_cap hn hp
  omega

theorem paired_18 (hn : S.card = 18) (ht : 47 ≤ triples S) :
    Paired S ∧
      ((triples S = 48 ∧ (ordinaryLines S).card = 9 ∧ leaves S = S) ∨
       (triples S = 47 ∧ (ordinaryLines S).card = 12 ∧ 3 ≤ internalDefects S (leaves S))) := by
  have he := pair_equation S
  rw [hn] at he
  have hp : Paired S := paired_of_surplus (by omega) (by omega) (by omega)
  refine ⟨hp, ?_⟩
  rw [hp.ordinary]
  by_cases h : triples S = 48
  · exact Or.inl ⟨h, by omega, even_all_leaves (by omega) (by omega)⟩
  have := upper_18 hn
  have := hp.many
  have := leaf_edge_count S
  exact Or.inr ⟨by omega, by omega, by omega⟩

theorem paired_20 (hn : S.card = 20) (ht : 59 ≤ triples S) :
    Paired S ∧
      ((triples S = 60 ∧ (ordinaryLines S).card = 10 ∧ leaves S = S) ∨
       (triples S = 59 ∧ (ordinaryLines S).card = 13 ∧ 4 ≤ internalDefects S (leaves S))) := by
  have he := pair_equation S
  rw [hn] at he
  have hp : Paired S := paired_of_surplus (by omega) (by omega) (by omega)
  refine ⟨hp, ?_⟩
  rw [hp.ordinary]
  by_cases h : triples S = 60
  · exact Or.inl ⟨h, by omega, even_all_leaves (by omega) (by omega)⟩
  have := upper_20 hn
  have := hp.many
  have := leaf_edge_count S
  exact Or.inr ⟨by omega, by omega, by omega⟩

end Small
end Orchard

#print axioms Orchard.defects_eq_ordinary
#print axioms Orchard.leaf_edge_count
#print axioms Orchard.exists_leaf_pair
#print axioms Orchard.Small.paired_18
#print axioms Orchard.Small.paired_20
