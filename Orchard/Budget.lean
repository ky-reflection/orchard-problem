import Orchard.PairCount
import Orchard.RealAdapters
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Consequences of exceeding the orchard formula

A defective pair is a pair on a line of size other than three.
The numerical budget in the Std proof now follows from a real violation.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

/-- A hypothetical violation, with no restrictions on the real configuration. -/
def Violates (S : Finset Point) : Prop := formula S.card < triples S

/-- Unordered pairs on lines of size at least five. Four-point lines
    are accounted for separately in the price tables. -/
def richCost (S : Finset Point) : ℕ :=
  ∑ l ∈ (lines S).filter (fun l => 5 ≤ (pointsOn S l).card),
    (pointsOn S l).card.choose 2

def defects (S : Finset Point) : ℕ :=
  (ordinaryLines S).card + 6 * (linesOfSize S 4).card + richCost S

def defectPairs (S : Finset Point) : Finset (Point × Point) :=
  S.offDiag.filter fun x => line x.1 x.2 ∉ tripleLines S

/-- The longest determined line, with value zero if no line is determined. -/
def maxLine (S : Finset Point) : ℕ :=
  (lines S).sup fun l => (pointsOn S l).card

theorem twice_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.triangle_succ, Nat.mul_add, ih, Nat.add_sub_cancel]
    cases m with
    | zero => rfl
    | succ m => rw [Nat.add_sub_cancel]; ring

private theorem pair_split (m : ℕ) (h : 2 ≤ m) :
    m * (m - 1) = (if m = 3 then 6 else 0) +
      2 * ((if m = 2 then 1 else 0) + 6 * (if m = 4 then 1 else 0) +
        (if 5 ≤ m then m.choose 2 else 0)) := by
  by_cases h₅ : 5 ≤ m
  · simp [h₅, show m ≠ 3 by omega, show m ≠ 2 by omega,
      show m ≠ 4 by omega, twice_choose_two]
  rcases (show m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl <;> decide

theorem pair_equation (S : Finset Point) :
    6 * triples S + 2 * defects S = S.card * (S.card - 1) := by
  rw [pair_partition]
  unfold defects ordinaryLines richCost triples tripleLines linesOfSize
  simp only [card_eq_sum_ones, sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro l hl
  have hm := (mem_lines.mp hl).2
  simpa only [← card_eq_sum_ones, mul_ite, mul_one, mul_zero] using (pair_split _ hm).symm

theorem int_pair_equation (S : Finset Point) :
    6 * (triples S : ℤ) + 2 * ((ordinaryLines S).card +
      6 * ((linesOfSize S 4).card : ℤ) + richCost S) =
    (S.card : ℤ) * ((S.card : ℤ) - 1) := by
  have he := congrArg (fun v : ℕ => (v : ℤ)) (pair_equation S)
  rw [Nat.mul_sub_one] at he
  rw [mul_sub, mul_one]
  have hsq : S.card ≤ S.card * S.card := by
    cases S.card with
    | zero => simp
    | succ n => exact Nat.le_mul_of_pos_right _ (by omega)
  simpa only [defects, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsq, Nat.cast_ofNat] using he

theorem card_defectPairs (S : Finset Point) : (defectPairs S).card = 2 * defects S := by
  have he := card_filter_add_card_filter_not
    (s := S.offDiag) (fun x => line x.1 x.2 ∈ tripleLines S)
  change (linePairs S (tripleLines S)).card + (defectPairs S).card = _ at he
  rw [← six_mul_triples, offDiag_card, ← Nat.mul_sub_one] at he
  exact Nat.add_left_cancel (he.trans (pair_equation S).symm)

/-- The exact residue improvement applies before any arrangement or cubic argument. -/
theorem Violates.budget {S : Finset Point} (h : Violates S) :
    (defects S : ℤ) ≤ (S.card : ℤ) - 4 - (if (S.card : ℤ) % 3 = 0 then 2 else 0) := by
  have hv : (S.card : ℤ) * ((S.card : ℤ) - 3) / 6 + 1 < (triples S : ℤ) := by
    rw [← int_formula]
    exact Int.ofNat_lt.mpr h
  simpa only [defects, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    OrchardRange.pair_budget _ _ _ _ _ hv (int_pair_equation S)

theorem mem_defectPairs {S : Finset Point} {x : Point × Point} :
    x ∈ defectPairs S ↔ x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 ≠ x.2 ∧
      (pointsOn S (line x.1 x.2)).card ≠ 3 := by
  simp only [defectPairs, mem_filter, mem_offDiag, mem_tripleLines]
  exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2,
      fun hc => h.2 ⟨⟨_, _, h.1.2.2, rfl⟩, hc⟩⟩,
    fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, fun hc => h.2.2.2 hc.2⟩⟩

theorem offDiag_subset_defect {S : Finset Point} {l : Set Point} (hl : IsLine l)
    (hc : (pointsOn S l).card ≠ 3) : (pointsOn S l).offDiag ⊆ defectPairs S := by
  intro x hx
  obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hx
  rw [mem_pointsOn] at hp hq
  refine mem_defectPairs.mpr ⟨hp.1, hq.1, hne, ?_⟩
  rwa [← line_unique hl hp.2 hq.2 hne]

theorem Violates.line_cap {S : Finset Point} (h : Violates S) (hn : 7 ≤ S.card)
    {l : Set Point} (hl : IsLine l) :
    ((pointsOn S l).card : ℤ) * ((pointsOn S l).card - (1 : ℤ)) ≤
      2 * ((S.card : ℤ) - 4) := by
  by_cases hc : (pointsOn S l).card = 3
  · rw [hc]
    norm_num
    omega
  have hp := card_le_card (offDiag_subset_defect hl hc)
  rw [offDiag_card, card_defectPairs] at hp
  have hb := h.budget
  rw [mul_sub, mul_one, ← Nat.cast_mul]
  omega

theorem Violates.maxLine_cap {S : Finset Point} (h : Violates S) (hn : 7 ≤ S.card) :
    (maxLine S : ℤ) * ((maxLine S : ℤ) - 1) ≤ 2 * ((S.card : ℤ) - 4) := by
  unfold maxLine
  by_cases he : (lines S).Nonempty
  · obtain ⟨l, hl, eq⟩ := Finset.exists_mem_eq_sup (lines S) he
      (fun l => (pointsOn S l).card)
    rw [eq]
    exact h.line_cap hn (mem_lines.mp hl).1
  rw [not_nonempty_iff_eq_empty.mp he, Finset.sup_empty]
  change (↑(0 : ℕ) : ℤ) * (↑(0 : ℕ) - 1) ≤ _
  omega

end Orchard

#print axioms Orchard.pair_equation
#print axioms Orchard.int_pair_equation
#print axioms Orchard.card_defectPairs
#print axioms Orchard.Violates.budget
#print axioms Orchard.Violates.maxLine_cap
