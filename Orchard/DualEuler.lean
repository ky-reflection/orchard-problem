import Orchard.DualWalls

/-!
# Euler count for the antipodal arrangement

Each nonempty sign chamber is an open convex cone. The two orientations
are counted separately throughout. At a vertex of multiplicity r the
contribution to the projective face count beyond the initial face is
r - 1. Repeated intersections are counted once per determined line.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

def weight (S : Finset Point) : ℕ := ∑ l ∈ lines S, ((pointsOn S l).card - 1)

variable {S : Finset Point} {p : Point} {l : Set Point}

theorem lines_subset_insert (S : Finset Point) (p : Point) :
    lines S ⊆ lines (insert p S) := by
  intro l hl
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
  obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp hx
  exact mem_image.mpr ⟨x, mem_offDiag.mpr
    ⟨mem_insert_of_mem h₁,mem_insert_of_mem h₂,hne⟩, rfl⟩

private theorem increment (hp : p ∉ S) (hl : l ∈ lines (insert p S)) :
    (pointsOn (insert p S) l).card - 1 =
      (if l ∈ lines S then (pointsOn S l).card - 1 else 0) +
      (if l ∈ fan S p then 1 else 0) := by
  obtain ⟨hi,hc⟩ := mem_lines.mp hl
  simp only [mem_fan hp hl, mem_lines, hi, true_and]
  by_cases hm : p ∈ l
  · rw [card_pointsOn_insert hp hm, ite_eq_left hm]
    rw [card_pointsOn_insert hp hm] at hc
    split <;> omega
  · rw [pointsOn_insert_of_notMem hm] at hc ⊢
    rw [ite_eq_left hc, ite_eq_right hm, Nat.add_zero]

theorem weight_insert (hp : p ∉ S) :
    weight (insert p S) = weight S + (fan S p).card := by
  have hl : ((lines (insert p S)).filter fun l => l ∈ lines S) = lines S :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (lines_subset_insert S p))
  have hf : ((lines (insert p S)).filter fun l => l ∈ fan S p) = fan S p :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (fan_subset hp))
  unfold weight
  conv => rhs; rhs; rw [card_eq_sum_ones]
  rw [← hl, ← hf, sum_filter, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun l hm => increment hp hm

theorem weight_edges (S : Finset Point) : weight S + (lines S).card = edges S := by
  unfold weight edges
  conv => lhs; rhs; rw [card_eq_sum_ones]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro l hl
  exact Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) (mem_lines.mp hl).2)

theorem chamber_count (hs : S.Nonempty) : (chambers S).card = 2 + 2 * weight S := by
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert p S hp ih =>
    rw [chambers_insert hp, weight_insert hp]
    by_cases h : S.Nonempty
    · rw [cells_support hp h, ih h]
      omega
    rw [not_nonempty_iff_eq_empty.mp h]
    simp [chambers, cells_empty, weight, lines, fan]

/-- Euler characteristic two on the antipodal lift. Here each primal
    line corresponds to two vertices and each wall cell to one edge. -/
theorem euler (hn : 2 ≤ S.card) :
    2 * (lines S).card + (chambers S).card =
      2 + ∑ p ∈ S, (walls S p).card := by
  have he := weight_edges S
  rw [walls_sum hn, chamber_count (card_pos.mp (by omega : 0 < S.card))]
  omega

end Orchard.Dual

#print axioms Orchard.Dual.weight_insert
#print axioms Orchard.Dual.chamber_count
#print axioms Orchard.Dual.euler
