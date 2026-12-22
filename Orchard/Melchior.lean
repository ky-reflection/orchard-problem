import Orchard.DualFacets
import Orchard.Budget
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Melchior's identity with the exact face error

We count both antipodal orientations. The error is the sum of d - 3
over the chambers with d sides. A chamber with at least four sides
contributes at most four times its error to the bad corner count.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

def Spans (S : Finset Point) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ r ∈ S, a ≠ b ∧ r ∉ line a b

def excess (S : Finset Point) : ℕ :=
  ∑ A ∈ chambers S, ((sides S A).card - 3)

def lineExcess (S : Finset Point) : ℕ :=
  ∑ l ∈ highLines S, ((pointsOn S l).card - 3)

def nontriangles (S : Finset Point) :=
  (chambers S).filter fun A => 4 ≤ (sides S A).card

def badCorners (S : Finset Point) : ℕ :=
  ∑ A ∈ nontriangles S, (sides S A).card

variable {S A : Finset Point}

theorem Spans.two (h : Spans S) : 2 ≤ S.card := by
  obtain ⟨a,ha,b,hb,_,_,hab,_⟩ := h
  exact one_lt_card.mpr ⟨a,ha,b,hb,hab⟩

theorem Spans.sides (h : Spans S) (ha : A ∈ chambers S) :
    3 ≤ (Dual.sides S A).card := by
  obtain ⟨_,ha',_,hb,_,hr,hab,hout⟩ := h
  exact three_sides ha ha' hb hr hab hout

theorem spans_of_triple (hn : 4 ≤ S.card) (ht : 0 < triples S) : Spans S := by
  obtain ⟨l,hl⟩ := card_pos.mp ht
  obtain ⟨hi,hc⟩ := mem_tripleLines.mp hl
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1 < (pointsOn S l).card by omega)
  have hnot : ¬ S ⊆ pointsOn S l := fun h => by have := card_le_card h; omega
  obtain ⟨r,hr,hout⟩ := not_subset.mp hnot
  obtain ⟨hp,hp'⟩ := mem_pointsOn.mp hp
  obtain ⟨hq,hq'⟩ := mem_pointsOn.mp hq
  refine ⟨p,hp,q,hq,r,hr,hpq,?_⟩
  rw [← line_unique hi hp' hq' hpq]
  exact fun h => hout (mem_pointsOn.mpr ⟨hr,h⟩)

theorem excess_eq (h : Spans S) :
    excess S + 3 * (chambers S).card = 4 * edges S := by
  rw [← sides_sum h.two, excess]
  conv => lhs; rhs; rhs; rw [card_eq_sum_ones]
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun A ha => by simpa using Nat.sub_add_cancel (h.sides ha)

theorem line_excess_eq (S : Finset Point) :
    edges S + (ordinaryLines S).card = 3 * (lines S).card + lineExcess S := by
  unfold edges ordinaryLines linesOfSize lineExcess highLines
  conv => lhs; rhs; rw [card_eq_sum_ones]
  conv => rhs; lhs; rhs; rw [card_eq_sum_ones]
  rw [sum_filter, sum_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro l hl
  have := (mem_lines.mp hl).2
  split_ifs <;> omega

theorem melchior (h : Spans S) :
    excess S + 6 + 2 * lineExcess S = 2 * (ordinaryLines S).card := by
  have he := euler h.two
  rw [walls_sum h.two] at he
  have := excess_eq h
  have := line_excess_eq S
  omega

theorem ordinary_lower (h : Spans S) :
    3 + lineExcess S ≤ (ordinaryLines S).card := by
  have := melchior h
  omega

theorem badCorners_le (S : Finset Point) : badCorners S ≤ 4 * excess S := by
  rw [badCorners, nontriangles, sum_filter, excess, mul_sum]
  apply sum_le_sum
  intro A _
  split <;> omega

theorem corner_bound (h : Spans S) :
    badCorners S + 24 + 8 * lineExcess S ≤ 8 * (ordinaryLines S).card := by
  have := melchior h
  have := badCorners_le S
  omega

end Orchard.Dual

#print axioms Orchard.Dual.spans_of_triple
#print axioms Orchard.Dual.melchior
#print axioms Orchard.Dual.ordinary_lower
#print axioms Orchard.Dual.corner_bound
