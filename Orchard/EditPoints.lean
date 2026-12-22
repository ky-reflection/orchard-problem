import Orchard.Lines

/-!
# Exact line counts after a single insertion or deletion

All counts refer to distinct affine lines. A line with four originals
becomes a triple on deleting one of them. A line with five or more does
not, and no hypothesis excluding either kind is needed.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

/-- Determined lines through `p` containing exactly `m` points of `S`.
The point `p` itself may be outside `S`. -/
def incidentLines (S : Finset Point) (p : Point) (m : ℕ) : Finset (Set Point) :=
  (linesOfSize S m).filter fun l => p ∈ l

variable {S : Finset Point} {p : Point} {l : Set Point} {m : ℕ}

theorem mem_incidentLines (hm : 2 ≤ m) :
    l ∈ incidentLines S p m ↔ (IsLine l ∧ (pointsOn S l).card = m) ∧ p ∈ l := by
  rw [incidentLines, mem_filter, mem_linesOfSize hm]

theorem pointsOn_insert_of_mem (h : p ∈ l) :
    pointsOn (insert p S) l = insert p (pointsOn S l) := by
  simp [pointsOn, filter_insert, h]

theorem pointsOn_insert_of_notMem (h : p ∉ l) :
    pointsOn (insert p S) l = pointsOn S l := by
  simp [pointsOn, filter_insert, h]

theorem card_pointsOn_insert (hp : p ∉ S) (h : p ∈ l) :
    (pointsOn (insert p S) l).card = (pointsOn S l).card + 1 := by
  rw [pointsOn_insert_of_mem h, card_insert_of_notMem]
  exact fun e => hp (mem_pointsOn.mp e).1

theorem incidentLines_insert (hp : p ∉ S) (hm : 2 ≤ m) :
    incidentLines (insert p S) p (m+1) = incidentLines S p m := by
  ext l
  rw [mem_incidentLines (by omega : 2 ≤ m+1), mem_incidentLines hm]
  by_cases h : p ∈ l
  · rw [card_pointsOn_insert hp h, Nat.add_right_cancel_iff]
  · simp [h]

theorem incidentLines_erase (hp : p ∈ S) (hm : 2 ≤ m) :
    incidentLines (S.erase p) p m = incidentLines S p (m+1) := by
  rw [← incidentLines_insert (notMem_erase p S) hm, insert_erase hp]

theorem lines_away_insert (S : Finset Point) (p : Point) (hm : 2 ≤ m) :
    ((linesOfSize (insert p S) m).filter fun l => p ∉ l) =
      ((linesOfSize S m).filter fun l => p ∉ l) := by
  ext l
  simp only [mem_filter, mem_linesOfSize hm]
  by_cases h : p ∈ l
  · simp [h]
  · rw [pointsOn_insert_of_notMem h]

/-- A line through the added point moves from multiplicity `m` to `m+1`. -/
theorem card_linesOfSize_insert (hp : p ∉ S) (hm : 2 ≤ m) :
    (linesOfSize (insert p S) (m+1)).card + (incidentLines S p (m+1)).card =
      (linesOfSize S (m+1)).card + (incidentLines S p m).card := by
  have splitCount (T : Finset Point) :
      (incidentLines T p (m+1)).card + ((linesOfSize T (m+1)).filter fun l => p ∉ l).card =
        (linesOfSize T (m+1)).card :=
    card_filter_add_card_filter_not (s := linesOfSize T (m+1)) (fun l => p ∈ l)
  have hi := splitCount (insert p S)
  rw [incidentLines_insert hp hm, lines_away_insert S p (by omega : 2 ≤ m+1)] at hi
  have hs := splitCount S
  omega

theorem card_linesOfSize_erase (hp : p ∈ S) (hm : 2 ≤ m) :
    (linesOfSize (S.erase p) (m+1)).card + (incidentLines S p (m+1)).card =
      (linesOfSize S (m+1)).card + (incidentLines S p (m+2)).card := by
  have he := card_linesOfSize_insert (notMem_erase p S) hm
  rw [insert_erase hp, incidentLines_erase hp hm,
    incidentLines_erase hp (by omega : 2 ≤ m+1)] at he
  exact he.symm

/-- A new point creates triples on ordinary lines and destroys triples
on previously three-point lines through that same point. -/
theorem triples_insert (hp : p ∉ S) :
    triples (insert p S) + (incidentLines S p 3).card =
      triples S + (incidentLines S p 2).card :=
  card_linesOfSize_insert hp (by decide : 2 ≤ 2)

/-- Deleting a point creates one triple for every four-point line through it. -/
theorem triples_erase (hp : p ∈ S) :
    triples (S.erase p) + (incidentLines S p 3).card =
      triples S + (incidentLines S p 4).card :=
  card_linesOfSize_erase hp (by decide : 2 ≤ 2)

theorem highLines_insert (hp : p ∉ S) :
    highLines (insert p S) = highLines S ∪ incidentLines S p 3 := by
  ext l
  rw [mem_union, mem_highLines, mem_highLines, mem_incidentLines (by decide : 2 ≤ 3)]
  by_cases h : p ∈ l
  · rw [card_pointsOn_insert hp h]
    by_cases hl : IsLine l
    · simp only [hl, true_and, h, and_true]
      omega
    · simp [hl]
  · simp [h, pointsOn_insert_of_notMem h]

theorem card_highLines_insert (hp : p ∉ S) :
    (highLines (insert p S)).card = (highLines S).card + (incidentLines S p 3).card := by
  rw [highLines_insert hp, card_union_of_disjoint]
  apply disjoint_left.mpr
  intro l hh ht
  have hi := (mem_highLines.mp hh).2
  rw [((mem_incidentLines (by decide : 2 ≤ 3)).mp ht).1.2] at hi
  omega

theorem card_highLines_erase (hp : p ∈ S) :
    (highLines (S.erase p)).card + (incidentLines S p 4).card = (highLines S).card := by
  have he := card_highLines_insert (notMem_erase p S)
  rw [insert_erase hp, incidentLines_erase hp (by decide : 2 ≤ 3)] at he
  exact he.symm

theorem triples_erase_of_no_high (hp : p ∈ S) (hh : highLines S = ∅) :
    triples (S.erase p) + (incidentLines S p 3).card = triples S := by
  have he := card_highLines_erase hp
  rw [hh, card_empty] at he
  rw [triples_erase hp]
  omega

end Orchard

#print axioms Orchard.triples_insert
#print axioms Orchard.triples_erase
#print axioms Orchard.card_highLines_insert
#print axioms Orchard.card_highLines_erase
