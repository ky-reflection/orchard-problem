import Orchard.EditPoints

/-!
# Two added points and the correction on their common line

The correction is signed. A connector containing two old points incurs
a loss of two compared with treating each insertion independently.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

/-- Signed change from an individual insertion outside `S`. -/
def insertionGain (S : Finset Point) (p : Point) : ℤ :=
  ((incidentLines S p 2).card : ℤ) - (incidentLines S p 3).card

/-- Correction as a function of the number of *old* points on the connector. -/
def connectorCorrection (k : ℕ) : ℤ :=
  if k = 1 then 1 else if k = 2 then -2 else if k = 3 then 1 else 0

variable {p q : Point} {S : Finset Point} {m : ℕ}

theorem triples_insert_int (hp : p ∉ S) :
    (triples (insert p S) : ℤ) = (triples S : ℤ) + insertionGain S p := by
  have he := triples_insert hp
  unfold insertionGain
  omega

/-- Outside the one connector, the incidences at `q` stay unchanged. -/
theorem incidentLines_insert_away (S : Finset Point) (hpq : p ≠ q) (hm : 2 ≤ m) :
    (incidentLines (insert p S) q m).erase (line p q) =
      (incidentLines S q m).erase (line p q) := by
  ext l
  rw [mem_erase, mem_erase, mem_incidentLines hm, mem_incidentLines hm]
  by_cases e : l = line p q
  · simp [e]
  by_cases hl : IsLine l
  · by_cases hq : q ∈ l
    · have hp : p ∉ l := fun h => e (line_unique hl h hq hpq)
      rw [pointsOn_insert_of_notMem hp]
    · simp [hq]
  · simp [hl]

private theorem card_split (L : Finset (Set Point)) (l : Set Point) :
    L.card = (L.erase l).card + if l ∈ L then 1 else 0 := by
  by_cases h : l ∈ L
  · rw [ite_eq_left h, card_erase_add_one h]
  · simp [h]

theorem card_incidentLines_insert (hp : p ∉ S) (hpq : p ≠ q) (hm : 2 ≤ m) :
    (incidentLines (insert p S) q m).card +
        (if (pointsOn S (line p q)).card = m then 1 else 0) =
      (incidentLines S q m).card +
        (if (pointsOn S (line p q)).card + 1 = m then 1 else 0) := by
  have hn : IsLine (line p q) := ⟨p, q, hpq, rfl⟩
  rw [card_split (incidentLines (insert p S) q m) (line p q),
    card_split (incidentLines S q m) (line p q), incidentLines_insert_away S hpq hm]
  simp only [mem_incidentLines hm, hn, right_mem_line, and_true, true_and,
    card_pointsOn_insert hp (left_mem_line p q)]
  omega

theorem insertionGain_insert (hp : p ∉ S) (hpq : p ≠ q) :
    insertionGain (insert p S) q =
      insertionGain S q + connectorCorrection (pointsOn S (line p q)).card := by
  have h₂ := card_incidentLines_insert hp hpq (by decide : 2 ≤ 2)
  have h₃ := card_incidentLines_insert hp hpq (by decide : 2 ≤ 3)
  unfold insertionGain connectorCorrection
  split_ifs at * <;> omega

/-- Exact correction for two new distinct points, with no cap on old line sizes. -/
theorem triples_insert_insert (hp : p ∉ S) (hq : q ∉ S) (hpq : p ≠ q) :
    (triples (insert q (insert p S)) : ℤ) =
      (triples S : ℤ) + insertionGain S p + insertionGain S q +
        connectorCorrection (pointsOn S (line p q)).card := by
  have hq' : q ∉ insert p S := by simp [hq, hpq.symm]
  rw [triples_insert_int hq', triples_insert_int hp, insertionGain_insert hp hpq]
  omega

theorem connectorCorrection_le_one (k : ℕ) : connectorCorrection k ≤ 1 := by
  unfold connectorCorrection
  split_ifs <;> omega

theorem triples_insert_insert_le (hp : p ∉ S) (hq : q ∉ S) (hpq : p ≠ q) :
    (triples (insert q (insert p S)) : ℤ) ≤
      (triples S : ℤ) + insertionGain S p + insertionGain S q + 1 := by
  rw [triples_insert_insert hp hq hpq]
  exact add_le_add_right (connectorCorrection_le_one _) _

end Orchard

#print axioms Orchard.insertionGain_insert
#print axioms Orchard.triples_insert_insert
#print axioms Orchard.triples_insert_insert_le
