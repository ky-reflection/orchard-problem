import Orchard.DualVertex
import Orchard.DualLayers
import Orchard.ConicBound

/-!
# Charging a high vertex by its multiplicity

Instead of all ordered pairs of its supports, charge a triangle at
the vertex to the two actual sides bounding the sector. This gives
a joint deduction for all originals on high lines.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (highPoints highPoints_bound)

def exceptional (S : Finset Point) :=
  (lines S).filter fun l => (pointsOn S l).card ≠ 3

def mass (S : Finset Point) : ℕ :=
  ∑ l ∈ exceptional S, (pointsOn S l).card

def atCount (S A : Finset Point) (l : Set Point) :=
  ((pointsOn S l).filter fun p => A ∈ atVertex S p l).card

variable {S A : Finset Point} {l : Set Point}

theorem two_at (ha : A ∈ broken S 0) :
    2 ≤ ∑ l ∈ exceptional S, atCount S A l := by
  obtain ⟨hm,ht⟩ := mem_filter.mp ha
  have hn : ¬ Good S A := (mem_filter.mp hm).2
  unfold Good at hn
  push Not at hn
  obtain ⟨p,hp,q,hq,hpq,hbad⟩ := hn ht
  have hs := sides_subset _ _ hp
  have hs' := sides_subset _ _ hq
  have hl : line p q ∈ exceptional S :=
    mem_filter.mpr ⟨mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hs,hs',hpq⟩,rfl⟩,hbad⟩
  have he := line_unique (l := line p q) ⟨p,q,hpq,rfl⟩
    (right_mem_line _ _) (left_mem_line _ _) hpq.symm
  apply le_trans _ (single_le_sum (f := atCount S A) (fun _ _ => Nat.zero_le _) hl)
  apply one_lt_card.mpr
  exact ⟨p,mem_filter.mpr ⟨mem_pointsOn.mpr ⟨hs,left_mem_line _ _⟩,
    mem_filter.mpr ⟨ht.1,ht,hp,q,hq,hpq,rfl⟩⟩,
    q,mem_filter.mpr ⟨mem_pointsOn.mpr ⟨hs',right_mem_line _ _⟩,
    mem_filter.mpr ⟨ht.1,ht,hq,p,hp,hpq.symm,he.symm⟩⟩,hpq⟩

theorem atCount_le (hl : l ∈ lines S) :
    ∑ A ∈ broken S 0, atCount S A l ≤ 8 * (pointsOn S l).card := by
  unfold atCount
  conv => lhs; arg 2; ext; rw [card_eq_sum_ones,sum_filter]
  rw [sum_comm,mul_comm,← sum_const_nat (s := pointsOn S l) (f := fun _ => 8) (fun _ _ => rfl)]
  apply sum_le_sum
  intro p hp
  rw [← sum_filter,← card_eq_sum_ones]
  exact le_trans (card_le_card fun _ h => (mem_filter.mp h).2) (atVertex_le hl hp)

theorem broken_mass (S : Finset Point) : (broken S 0).card ≤ 4 * mass S := by
  have hh : (broken S 0).card * 2 ≤ 8 * mass S := by
    rw [← sum_const_nat (s := broken S 0) (f := fun _ => 2) (fun _ _ => rfl),mass,mul_sum]
    apply le_trans (sum_le_sum fun _ ha => two_at ha)
    rw [sum_comm]
    exact sum_le_sum fun _ hl => atCount_le (mem_filter.mp hl).1
  omega

theorem mass_le (S : Finset Point) :
    2 * mass S ≤ 4 * (ordinaryLines S).card + 8 * (linesOfSize S 4).card + richCost S := by
  unfold mass exceptional richCost ordinaryLines linesOfSize
  simp only [card_eq_sum_ones,sum_filter,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro l hl
  simp only [← card_eq_sum_ones]
  have hm := (mem_lines.mp hl).2
  have hh : 5 ≤ (pointsOn S l).card → 2 * (pointsOn S l).card ≤ (pointsOn S l).card.choose 2 := by
    intro h
    have h₁ := Nat.mul_le_mul_left (pointsOn S l).card (show 4 ≤ (pointsOn S l).card-1 by omega)
    have h₂ := twice_choose_two (pointsOn S l).card
    omega
  split_ifs <;> omega

theorem cost_weighted (h : Spans S) :
    cost S 0 + 36 * (highPoints S).card ≤ 32 * defects S := by
  rw [cost_eq h]
  have := corner_bound h
  have := broken_mass S
  have := mass_le S
  have := highPoints_bound S
  unfold defects
  omega

theorem cost_three_weighted (h : Spans S) :
    cost S 3 + 792 * (highPoints S).card ≤ 704 * defects S := by
  have := cost_weighted h
  have := layer_zero S
  have h₁ : (layer S 1).card ≤ (layer S 0).card * 2 := layer_succ S 0
  have h₂ : (layer S 2).card ≤ (layer S 1).card * 2 := layer_succ S 1
  rw [cost_succ,cost_succ,cost_succ]
  omega

end Orchard.Dual

#print axioms Orchard.Dual.broken_mass
#print axioms Orchard.Dual.mass_le
#print axioms Orchard.Dual.cost_weighted
#print axioms Orchard.Dual.cost_three_weighted
