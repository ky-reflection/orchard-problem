import Orchard.Cuts
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Vertices of small defect degree

When the exact triple count exceeds the formula by h, put
b = gcd(n,3) + 3h. Odd configurations have at least b isolated
vertices. Even ones have at least n/2 + b leaves, each lying on at
least b - 1 triples whose vertices are all leaves.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

def isolated (S : Finset Point) := S.filter fun p => defectDegree S p = 0

def leaves (S : Finset Point) := S.filter fun p => defectDegree S p = 1

def leafTriples (S : Finset Point) (p : Point) :=
  (incidentLines S p 3).filter fun l => pointsOn S l ⊆ leaves S

def savings (S : Finset Point) : ℕ :=
  (if S.card % 3 = 0 then 3 else 1) + 3 * (triples S - formula S.card)

variable {S : Finset Point} {p : Point}

theorem savings_eq (h : formula S.card ≤ triples S) :
    defects S + savings S = S.card := by
  have he := int_pair_equation S
  have hf := six_formula S.card
  rw [mul_sub, mul_one] at he
  simp only [defects, savings]
  by_cases ht : S.card % 3 = 0
  · rw [ite_eq_left ht]
    rw [ite_eq_left (by omega)] at hf
    omega
  rw [ite_eq_right ht]
  rw [ite_eq_right (by omega)] at hf
  omega

theorem Violates.savings_ge (h : Violates S) : 4 ≤ savings S := by
  unfold savings
  unfold Violates at h
  split <;> omega

theorem odd_isolated (h : formula S.card ≤ triples S) (hn : S.card % 2 = 1) :
    savings S ≤ (isolated S).card := by
  have hs : isolated S ⊆ S := filter_subset _ _
  have hb : ∑ p ∈ S \ isolated S, 2 ≤ ∑ p ∈ S \ isolated S, defectDegree S p := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hp, he⟩ := mem_sdiff.mp hp
    have hne : defectDegree S p ≠ 0 := fun hz => he (mem_filter.mpr ⟨hp, hz⟩)
    have := degree_parity hp
    omega
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset hs] at hb
  have hu := sum_sdiff hs (f := defectDegree S)
  rw [sum_defectDegree] at hu
  have := savings_eq h
  omega

theorem even_leaves (h : formula S.card ≤ triples S) (hn : S.card % 2 = 0) :
    S.card / 2 + savings S ≤ (leaves S).card := by
  have hs : leaves S ⊆ S := filter_subset _ _
  have hb : ∑ p ∈ S \ leaves S, 3 ≤ ∑ p ∈ S \ leaves S, defectDegree S p := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hp, he⟩ := mem_sdiff.mp hp
    have hne : defectDegree S p ≠ 1 := fun hz => he (mem_filter.mpr ⟨hp, hz⟩)
    have hpar := degree_parity hp
    have hpos := card_pos.mpr (show S.Nonempty from ⟨p, hp⟩)
    omega
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset hs] at hb
  have hu := sum_sdiff hs (f := defectDegree S)
  have hl : ∑ p ∈ leaves S, defectDegree S p = (leaves S).card * 1 :=
    sum_const_nat fun _ hp => (mem_filter.mp hp).2
  rw [sum_defectDegree, hl] at hu
  have := savings_eq h
  omega

theorem even_components {A : Finset Point} (hA : A ⊆ S) (hn : S.card % 2 = 0) (hc : cut S A = 0) :
    A.card % 2 = 0 := by
  have h := cut_parity hA
  by_cases hs : S.card = 0
  · have := card_le_card hA
    omega
  rw [Nat.mul_mod, show (S.card - 1) % 2 = 1 by omega, Nat.mul_one, Nat.mod_mod] at h
  omega

theorem leaf_triples (h : formula S.card ≤ triples S) (hn : S.card % 2 = 0)
    (hp : p ∈ leaves S) :
    savings S - 1 ≤ (leafTriples S p).card := by
  obtain ⟨hps, hd⟩ := mem_filter.mp hp
  let L := incidentLines S p 3
  have hs : L.filter (fun l => ¬ pointsOn S l ⊆ leaves S) ⊆
      (S \ leaves S).image (line p) := by
    intro l hl
    obtain ⟨hl, he⟩ := mem_filter.mp hl
    obtain ⟨q, hq, hq'⟩ := not_subset.mp he
    obtain ⟨hqs, hql⟩ := mem_pointsOn.mp hq
    obtain ⟨⟨hli, _⟩, hpl⟩ := (mem_incidentLines (by decide : 2 ≤ 3)).mp hl
    have hpq : p ≠ q := fun he => hq' (he ▸ hp)
    exact mem_image.mpr ⟨q, mem_sdiff.mpr ⟨hqs, hq'⟩, (line_unique hli hpl hql hpq).symm⟩
  have hb := (card_le_card hs).trans card_image_le
  rw [card_sdiff_of_subset (show leaves S ⊆ S from filter_subset _ _)] at hb
  have he := card_filter_add_card_filter_not (s := L) (fun l => pointsOn S l ⊆ leaves S)
  have hle := card_le_card (show leaves S ⊆ S from filter_subset _ _)
  have hl := even_leaves h hn
  have ht := incident_partition hps
  change 2 * L.card + defectDegree S p = S.card - 1 at ht
  unfold leafTriples
  change savings S - 1 ≤ (L.filter (fun l => pointsOn S l ⊆ leaves S)).card
  omega

end Orchard

#print axioms Orchard.savings_eq
#print axioms Orchard.odd_isolated
#print axioms Orchard.even_leaves
#print axioms Orchard.even_components
#print axioms Orchard.leaf_triples
