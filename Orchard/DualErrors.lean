import Orchard.DualCorners
import Orchard.Degrees

/-!
# The cost of exceptional vertices and nontriangular chambers

Every triangle containing an exceptional corner supplies at least two
ordered defective pairs of sides. For fixed sides there are at most
eight triangles, counting both antipodal orientations.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

def failed (S : Finset Point) (d : ℕ) :=
  (chambers S).filter fun A => ¬ Patch S A d

def broken (S : Finset Point) (d : ℕ) :=
  (failed S d).filter fun A => Tri S A

def cost (S : Finset Point) (d : ℕ) : ℕ :=
  ∑ A ∈ failed S d, (sides S A).card

def defective (S A : Finset Point) :=
  (defectPairs S).filter fun x => A ∈ corners S x.1 x.2

def errors (S : Finset Point) (d : ℕ) (p : Point) : ℕ :=
  ((failed S d).filter fun A => p ∈ sides S A).card

variable {S A : Finset Point} {d : ℕ}

theorem count_errors (S : Finset Point) (d : ℕ) : ∑ p ∈ S, errors S d p = cost S d := by
  simp only [errors,cost,sides,card_eq_sum_ones,sum_filter,mem_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro A ha
  exact sum_congr rfl fun p hp => by simp [hp]

theorem cost_eq (h : Spans S) (d : ℕ) :
    cost S d = badCorners S + 3 * (broken S d).card := by
  unfold cost badCorners nontriangles broken failed
  conv => rhs; rhs; rhs; rw [card_eq_sum_ones]
  simp only [sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro A ha
  have hd := h.sides ha
  by_cases ht : Tri S A
  · simp only [ht,ht.2,ite_true]
    split <;> norm_num
  · have hn : ¬ Patch S A d := fun hh => ht hh.tri
    have hm : 4 ≤ (sides S A).card := by
      have : (sides S A).card ≠ 3 := fun he => ht ⟨ha,he⟩
      omega
    simp [ht,hn,hm]

theorem two_defects (ha : A ∈ broken S 0) : 2 ≤ (defective S A).card := by
  obtain ⟨hm,ht⟩ := mem_filter.mp ha
  have hn : ¬ Good S A := (mem_filter.mp hm).2
  unfold Good at hn
  push Not at hn
  obtain ⟨p,hp,q,hq,hpq,hbad⟩ := hn ht
  have he : (p,q) ∈ defectPairs S :=
    mem_defectPairs.mpr ⟨sides_subset _ _ hp,sides_subset _ _ hq,hpq,hbad⟩
  exact one_lt_card.mpr
    ⟨(p,q),mem_filter.mpr ⟨he,mem_filter.mpr ⟨ht.1,ht,hp,hq⟩⟩,
      (q,p),mem_filter.mpr ⟨defectPairs_symm he,mem_filter.mpr ⟨ht.1,ht,hq,hp⟩⟩,
      fun h => hpq (congrArg Prod.fst h)⟩

theorem broken_zero (S : Finset Point) : (broken S 0).card ≤ 8 * defects S := by
  have h₁ : (broken S 0).card * 2 ≤ ∑ A ∈ broken S 0, (defective S A).card := by
    rw [← sum_const_nat (s := broken S 0) (f := fun _ => 2) (fun _ _ => rfl)]
    exact sum_le_sum fun _ ha => two_defects ha
  have h₂ : ∑ A ∈ broken S 0, (defective S A).card ≤ (defectPairs S).card * 8 := by
    rw [← sum_const_nat (s := defectPairs S) (f := fun _ => 8) (fun _ _ => rfl)]
    unfold defective
    conv => lhs; arg 2; ext; rw [card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro x hx
    rw [← sum_filter,← card_eq_sum_ones]
    apply le_trans _ (corners_le S (mem_defectPairs.mp hx).2.2.1)
    exact card_le_card fun _ h => (mem_filter.mp h).2
  rw [card_defectPairs] at h₂
  omega

theorem cost_zero (h : Spans S) : cost S 0 ≤ 32 * defects S := by
  rw [cost_eq h]
  have h₁ := corner_bound h
  have h₂ := broken_zero S
  unfold defects at *
  omega

end Orchard.Dual

#print axioms Orchard.Dual.count_errors
#print axioms Orchard.Dual.cost_eq
#print axioms Orchard.Dual.broken_zero
#print axioms Orchard.Dual.cost_zero
