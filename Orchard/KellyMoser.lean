import Orchard.KMColumns
import Orchard.Sylvester
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Kelly–Moser bound in the real affine plane

Kelly and Moser, *On the Number of Ordinary Lines Determined by n Points*
(1958), Theorem 3.6, DOI 10.4153/CJM-1958-024-6. We replace the
residence of a point with exposed coefficient pairs of normalized lines.
The count applies to arbitrary line sizes.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard
open KM

theorem sum_ordinary_incidence (S : Finset Point) :
    ∑ p ∈ S, (incidentLines S p 2).card = 2 * (ordinaryLines S).card := by
  have h : ∑ l ∈ ordinaryLines S, (pointsOn S l).card = (ordinaryLines S).card * 2 :=
    sum_const_nat fun _ hl => (mem_ordinaryLines.mp hl).2
  rw [mul_comm, ← h]
  change ∑ p ∈ S, ((ordinaryLines S).filter fun l => p ∈ l).card = _
  simp only [pointsOn, card_eq_sum_ones, sum_filter]
  rw [sum_comm]

namespace KM

def exposedAt (S : Finset Point) (l : Set Point) : Finset Point :=
  S.filter fun p => l ∈ neighbours S p

theorem sum_neighbours (S : Finset Point) :
    ∑ p ∈ S, (neighbours S p).card = ∑ l ∈ ordinaryLines S, (exposedAt S l).card := by
  have h (l : Set Point) (hl : l ∈ ordinaryLines S) :
      exposedAt S l = S.filter fun p => ∃ d ∈ vertices (dual S p), plane p d = l := by
    ext p
    simp only [exposedAt, mem_filter, neighbours, hl, true_and]
  calc
    _ = ∑ l ∈ ordinaryLines S,
        (S.filter fun p => ∃ d ∈ vertices (dual S p), plane p d = l).card := by
      simp only [neighbours, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    _ = _ := sum_congr rfl fun l hl => congrArg card (h l hl).symm

theorem sum_column_le (S : Finset Point) :
    ∑ p ∈ S, (neighbours S p).card ≤ 4 * (ordinaryLines S).card := by
  rw [sum_neighbours, mul_comm]
  apply le_trans _ (sum_const_nat (s := ordinaryLines S) (f := fun _ => 4)
    (fun _ _ => rfl)).le
  exact sum_le_sum fun _ hl => column_bound hl

theorem sum_row_le {S : Finset Point} (hn : 3 ≤ S.card) (ho : 0 < (ordinaryLines S).card) :
    6 * S.card ≤ 3 * (2 * (ordinaryLines S).card) + 2 * ∑ p ∈ S, (neighbours S p).card := by
  have h : ∑ _ ∈ S, 6 ≤ ∑ p ∈ S,
      (3 * (incidentLines S p 2).card + 2 * (neighbours S p).card) :=
    sum_le_sum fun _ hp => row_bound hp hn ho
  rw [sum_const, smul_eq_mul, mul_comm S.card, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_ordinary_incidence] at h
  exact h

end KM

variable {S : Finset Point} {a b r : Point}

/-- A linear lower bound for the number of ordinary lines. -/
theorem kelly_moser (ha : a ∈ S) (hb : b ∈ S) (hr : r ∈ S)
    (hab : a ≠ b) (hout : r ∉ line a b) : 3 * S.card ≤ 7 * (ordinaryLines S).card := by
  have har : a ≠ r := fun h => hout (h ▸ left_mem_line a b)
  have hbr : b ≠ r := fun h => hout (h ▸ right_mem_line a b)
  have hn : 3 ≤ S.card := two_lt_card.mpr ⟨a, ha, b, hb, r, hr, hab, har, hbr⟩
  have h₁ := sum_row_le hn (ordinary_of_noncollinear ha hb hr hab hout)
  have h₂ := sum_column_le S
  omega

theorem kelly_moser_of_triple (hn : 4 ≤ S.card) (ht : 0 < triples S) :
    3 * S.card ≤ 7 * (ordinaryLines S).card := by
  have h₁ := sum_row_le (by omega) (ordinary_of_triple hn ht)
  have h₂ := sum_column_le S
  omega

end Orchard

#print axioms Orchard.sum_ordinary_incidence
#print axioms Orchard.KM.sum_neighbours
#print axioms Orchard.kelly_moser
#print axioms Orchard.kelly_moser_of_triple
