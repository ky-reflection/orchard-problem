import Orchard.Degrees
import research.translation.SparseGrid

/-!
# Bad-Degree Point Filtering (Phase 7.1B)

Points of high defect degree form a small subset of `S` by averaging the
defect-degree sum identity `∑ p ∈ S, defectDegree S p = 2 * defects S`.
All bounds are stated in division-free natural-number arithmetic.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC

theorem sum_defectDegree (S : Finset Point) :
    ∑ p ∈ S, defectDegree S p = 2 * defects S :=
  Orchard.sum_defectDegree S

def badSet (S : Finset Point) (Δ : ℕ) : Finset Point :=
  S.filter fun p => Δ < defectDegree S p

def goodSet (S : Finset Point) (Δ : ℕ) : Finset Point :=
  S.filter fun p => defectDegree S p ≤ Δ

theorem badSet_subset (S : Finset Point) (Δ : ℕ) : badSet S Δ ⊆ S :=
  filter_subset _ S

theorem goodSet_subset (S : Finset Point) (Δ : ℕ) : goodSet S Δ ⊆ S :=
  filter_subset _ S

theorem disjoint_badSet_goodSet (S : Finset Point) (Δ : ℕ) :
    Disjoint (badSet S Δ) (goodSet S Δ) := by
  refine disjoint_left.mpr fun p hpB hpG => ?_
  have h1 := (mem_filter.mp hpB).2
  have h2 := (mem_filter.mp hpG).2
  omega

theorem badSet_union_goodSet (S : Finset Point) (Δ : ℕ) :
    badSet S Δ ∪ goodSet S Δ = S := by
  ext p
  simp only [badSet, goodSet, mem_union, mem_filter]
  constructor
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  · intro hp
    by_cases h : Δ < defectDegree S p
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, Nat.le_of_not_lt h⟩

theorem badSet_card_bound (S : Finset Point) (Δ : ℕ) :
    (Δ + 1) * (badSet S Δ).card ≤ 2 * defects S := by
  calc
    (Δ + 1) * (badSet S Δ).card
        = ∑ _p ∈ badSet S Δ, (Δ + 1) := by
          rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ p ∈ badSet S Δ, defectDegree S p := by
          refine sum_le_sum fun p hp => ?_
          have h := (mem_filter.mp hp).2
          omega
    _ ≤ ∑ p ∈ S, defectDegree S p :=
          sum_le_sum_of_subset (badSet_subset S Δ)
    _ = 2 * defects S := sum_defectDegree S

theorem badPoint_pair_mass (S : Finset Point) (Δ : ℕ) :
    Grid.mass S S (fun x y => x ∈ badSet S Δ ∨ y ∈ badSet S Δ) ≤
      2 * S.card * (badSet S Δ).card := by
  have hor :
      Grid.mass S S (fun x y => x ∈ badSet S Δ ∨ y ∈ badSet S Δ) ≤
        Grid.mass S S (fun x _ => x ∈ badSet S Δ) +
        Grid.mass S S (fun _ y => y ∈ badSet S Δ) := by
    unfold Grid.mass
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    by_cases hx : x ∈ badSet S Δ <;> by_cases hy : y ∈ badSet S Δ <;> simp [hx, hy]
  have hleft : Grid.mass S S (fun x _ => x ∈ badSet S Δ) = S.card * (badSet S Δ).card := by
    calc
      Grid.mass S S (fun x _ => x ∈ badSet S Δ)
          = ∑ x ∈ S, if x ∈ badSet S Δ then S.card else 0 := by
            unfold Grid.mass
            refine sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ badSet S Δ <;> simp [hx]
      _ = ∑ _x ∈ S.filter (fun x => x ∈ badSet S Δ), S.card := by
            rw [sum_filter]
      _ = ∑ _x ∈ badSet S Δ, S.card := by
            congr 1
            ext x
            simp only [mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨badSet_subset S Δ h, h⟩⟩
      _ = S.card * (badSet S Δ).card := by
            rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have hright : Grid.mass S S (fun _ y => y ∈ badSet S Δ) = S.card * (badSet S Δ).card := by
    rw [Grid.transpose]
    exact hleft
  calc
    Grid.mass S S (fun x y => x ∈ badSet S Δ ∨ y ∈ badSet S Δ)
        ≤ Grid.mass S S (fun x _ => x ∈ badSet S Δ) +
          Grid.mass S S (fun _ y => y ∈ badSet S Δ) := hor
    _ = S.card * (badSet S Δ).card + S.card * (badSet S Δ).card := by rw [hleft, hright]
    _ = 2 * S.card * (badSet S Δ).card := by ring

theorem badPoint_pair_budget (S : Finset Point) (Δ : ℕ) :
    (Δ + 1) * Grid.mass S S (fun x y => x ∈ badSet S Δ ∨ y ∈ badSet S Δ) ≤
      4 * S.card * defects S := by
  calc
    (Δ + 1) * Grid.mass S S (fun x y => x ∈ badSet S Δ ∨ y ∈ badSet S Δ)
        ≤ (Δ + 1) * (2 * S.card * (badSet S Δ).card) :=
          Nat.mul_le_mul_left _ (badPoint_pair_mass S Δ)
    _ = 2 * S.card * ((Δ + 1) * (badSet S Δ).card) := by ring
    _ ≤ 2 * S.card * (2 * defects S) :=
          Nat.mul_le_mul_left _ (badSet_card_bound S Δ)
    _ = 4 * S.card * defects S := by ring

#print axioms sum_defectDegree
#print axioms badSet_subset
#print axioms goodSet_subset
#print axioms disjoint_badSet_goodSet
#print axioms badSet_union_goodSet
#print axioms badSet_card_bound
#print axioms badPoint_pair_mass
#print axioms badPoint_pair_budget

end Orchard.RealRows.TheoremC
