import Orchard.DualPair
import Orchard.EditPoints
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Distinct cuts on a supporting projective line

The dual wall of an original p is cut by the other originals. Two
tests produce the same pair of rays exactly when their primal lines
through p agree. Each distinct line contributes two open sign cells.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual

def fan (S : Finset Point) (p : Point) := S.image (line p)

def walls (S : Finset Point) (p : Point) := cells (S.erase p) {p}

def edges (S : Finset Point) := ∑ l ∈ lines S, (pointsOn S l).card

variable {S : Finset Point} {p q : Point} {l : Set Point}

theorem line_mem_fan (hp : p ∉ S) (hpq : p ≠ q) :
    line p q ∈ fan S p ↔ ∃ r ∈ S, r ∈ line p q := by
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := mem_image.mp h
    exact ⟨r,hr,he ▸ right_mem_line p r⟩
  · rintro ⟨r,hr,h⟩
    have hpr : p ≠ r := fun he => hp (he.symm ▸ hr)
    exact mem_image.mpr ⟨r,hr,(line_unique ⟨p,q,hpq,rfl⟩ (left_mem_line _ _) h hpr).symm⟩

theorem cells_support (hp : p ∉ S) (hs : S.Nonempty) :
    (cells S {p}).card = 2 * (fan S p).card := by
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert q S hq ih =>
    have hpq : p ≠ q := fun he => hp (he.symm ▸ mem_insert_self _ _)
    have hp' : p ∉ S := fun h => hp (mem_insert_of_mem h)
    rw [cells_insert hq (transverse_singleton hpq.symm),
      show fan (insert q S) p = insert (line p q) (fan S p) from image_insert _ _ _]
    by_cases h : S.Nonempty
    · rw [ih hp' h, Finset.pair_comm q p]
      by_cases hm : line p q ∈ fan S p
      · rw [cells_pair_zero hpq ((line_mem_fan hp' hpq).mp hm), card_empty,
          insert_eq_of_mem hm, Nat.add_zero]
      · have hn : ∀ r ∈ S, r ∉ line p q :=
          fun r hr he => hm ((line_mem_fan hp' hpq).mpr ⟨r,hr,he⟩)
        rw [cells_pair hpq h hn, card_insert_of_notMem hm]
        omega
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp [cells_empty, fan]

theorem fan_subset (hp : p ∉ S) : fan S p ⊆ lines (insert p S) := by
  intro l hl
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hl
  have hne : p ≠ q := fun he => hp (he.symm ▸ hq)
  exact mem_image.mpr ⟨(p,q), mem_offDiag.mpr
    ⟨mem_insert_self _ _,mem_insert_of_mem hq,hne⟩, rfl⟩

theorem mem_fan (hp : p ∉ S) (hl : l ∈ lines (insert p S)) :
    l ∈ fan S p ↔ p ∈ l := by
  constructor
  · intro h
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact left_mem_line p q
  · intro hpl
    obtain ⟨hi,hc⟩ := mem_lines.mp hl
    rw [card_pointsOn_insert hp hpl] at hc
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (pointsOn S l).card by omega)
    obtain ⟨hq,hql⟩ := mem_pointsOn.mp hq
    have hpq : p ≠ q := fun he => hp (he.symm ▸ hq)
    exact mem_image.mpr ⟨q,hq,(line_unique hi hpl hql hpq).symm⟩

theorem fan_eq (hp : p ∈ S) :
    fan (S.erase p) p = (lines S).filter (fun l => p ∈ l) := by
  have hsub := fan_subset (notMem_erase p S)
  rw [insert_erase hp] at hsub
  ext l
  rw [mem_filter]
  have hm (hl : l ∈ lines S) : l ∈ fan (S.erase p) p ↔ p ∈ l :=
    mem_fan (notMem_erase _ _) (by rwa [insert_erase hp])
  exact ⟨fun h => ⟨hsub h,(hm (hsub h)).mp h⟩,fun h => (hm h.1).mpr h.2⟩

theorem fan_sum (S : Finset Point) :
    ∑ p ∈ S, (fan (S.erase p) p).card = edges S := by
  calc
    _ = ∑ p ∈ S, ((lines S).filter fun l => p ∈ l).card :=
      sum_congr rfl fun _ hp => congrArg Finset.card (fan_eq hp)
    _ = _ := by
      unfold edges pointsOn
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]

theorem walls_count (hp : p ∈ S) (hn : 2 ≤ S.card) :
    (walls S p).card = 2 * (fan (S.erase p) p).card := by
  apply cells_support (notMem_erase _ _)
  rw [← card_pos, card_erase_of_mem hp]
  omega

theorem walls_sum (hn : 2 ≤ S.card) :
    ∑ p ∈ S, (walls S p).card = 2 * edges S := by
  rw [← fan_sum, mul_sum]
  exact sum_congr rfl fun _ hp => walls_count hp hn

end Orchard.Dual

#print axioms Orchard.Dual.cells_support
#print axioms Orchard.Dual.fan_sum
#print axioms Orchard.Dual.walls_sum
