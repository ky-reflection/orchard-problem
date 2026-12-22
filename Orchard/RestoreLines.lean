import Orchard.Melchior

/-!
# Original triples and ordinary lines after restoration

Let S be the original configuration and P the full set of coset
points. Each line in their union has a number of original, coset
and common points. Summing a single line inequality accounts for
all three pairs lost to each original triple meeting the exterior.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Restoration

variable {S P B T : Finset Point} {l : Set Point}

def outer (S P : Finset Point) : Finset (Set Point) :=
  (tripleLines S).filter fun l => (pointsOn (S ∩ P) l).card < 3

def twos (S P : Finset Point) : Finset (Set Point) :=
  (tripleLines S).filter fun l => (pointsOn (S ∩ P) l).card = 2

def chords (S P : Finset Point) : Finset (Set Point) :=
  (twos S P).filter fun l => 3 ≤ (pointsOn P l).card

def inner (S P : Finset Point) : Finset (Set Point) :=
  (tripleLines S).filter fun l => (pointsOn (S ∩ P) l).card = 3

def pairs (m : ℕ) := m * (m-1)

theorem pairs_add (a b : ℕ) : pairs (a+b) = pairs a + 2*a*b + pairs b := by
  have h (n : ℕ) : pairs n + n = n*n := by
    rw [pairs, Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_self _)]
  apply Nat.add_right_cancel (m := a+b)
  rw [h, show pairs a + 2*a*b + pairs b + (a+b) =
      (pairs a+a) + 2*a*b + (pairs b+b) by omega, h, h]
  ring

theorem pairs_mono {a b : ℕ} (h : a ≤ b) : pairs a ≤ pairs b :=
  Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)

theorem points_mono (h : B ⊆ T) (l : Set Point) :
    (pointsOn B l).card ≤ (pointsOn T l).card := card_le_card (filter_subset_filter _ h)

theorem on_sizes (S P : Finset Point) (l : Set Point) :
    (pointsOn S l).card + (pointsOn P l).card =
      (pointsOn (S ∪ P) l).card + (pointsOn (S ∩ P) l).card := by
  have hu : pointsOn (S ∪ P) l = pointsOn S l ∪ pointsOn P l := by
    ext x
    simp only [mem_pointsOn, mem_union]
    tauto
  have hi : pointsOn (S ∩ P) l = pointsOn S l ∩ pointsOn P l := by
    ext x
    simp only [mem_pointsOn, mem_inter]
    tauto
  rw [hu, hi, card_union_add_card_inter]

theorem lines_mono (h : B ⊆ T) : lines B ⊆ lines T := by
  intro l hl
  exact mem_lines.mpr ⟨(mem_lines.mp hl).1, (mem_lines.mp hl).2.trans (points_mono h l)⟩

theorem pairs_sum (h : B ⊆ T) :
    pairs B.card = ∑ l ∈ lines T, pairs (pointsOn B l).card := by
  have he : linePairs B (lines T) = B.offDiag := by
    apply filter_true_of_mem
    exact fun x hx => lines_mono h (mem_image_of_mem (fun x : Point × Point => line x.1 x.2) hx)
  unfold pairs
  rw [← card_linePairs B (fun _ hm => (mem_lines.mp hm).1), he, offDiag_card, Nat.mul_sub_one]

theorem card_on {X L : Finset (Set Point)} (h : X ⊆ L) :
    X.card = ∑ l ∈ L, if l ∈ X then 1 else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h]
  simp

theorem ordinary_on (h : B ⊆ T) :
    (ordinaryLines B).card = ∑ l ∈ lines T, if (pointsOn B l).card = 2 then 1 else 0 := by
  rw [card_on (show ordinaryLines B ⊆ lines T from (filter_subset _ _).trans (lines_mono h))]
  apply sum_congr rfl
  intro l hl
  have he : l ∈ ordinaryLines B ↔ (pointsOn B l).card = 2 := by
    rw [ordinaryLines, linesOfSize, mem_filter, mem_lines]
    exact ⟨fun h => h.2, fun e => ⟨⟨(mem_lines.mp hl).1, e.ge⟩, e⟩⟩
  simp only [he]

private theorem spent_on_line (c t : ℕ) (hc : c ≤ t) (ha : Prop) [Decidable ha]
    (hy : ha → 3 ≤ t ∧ c + 1 ≤ t) :
    2 * (if t = 2 then 1 else 0) + 6 * (if ha then 1 else 0) + pairs c ≤
      2 * (if c = 2 then 1 else 0) + pairs t := by
  by_cases e : ha
  · obtain ⟨ht,hct⟩ := hy e
    rw [ite_eq_left e, ite_eq_right (by omega : t ≠ 2)]
    by_cases hc' : c ≤ 2
    · have hh := pairs_mono ht
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;>
        norm_num [pairs] at hh ⊢ <;> omega
    · have hh := pairs_mono hct
      rw [pairs_add, show pairs 1 = 0 by rfl] at hh
      omega
  rw [ite_eq_right e]
  by_cases ht : t = 2
  · subst t
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;> decide
  have := pairs_mono hc
  rw [ite_eq_right ht]
  omega

/-- The total number of pairs on the enlarged set pays for both the
ordinary lines that survive and the original triples with outsiders. -/
theorem spent (S P : Finset Point) :
    2 * (ordinaryLines (S ∪ P)).card + 6 * (outer S P).card + pairs P.card ≤
      2 * (ordinaryLines P).card + pairs (S ∪ P).card := by
  have ho : outer S P ⊆ lines (S ∪ P) :=
    (filter_subset _ _).trans ((filter_subset _ _).trans (lines_mono subset_union_left))
  rw [ordinary_on (Subset.refl (S ∪ P)), card_on ho, pairs_sum (subset_union_right (s₁ := S)),
    ordinary_on (subset_union_right (s₁ := S)), pairs_sum (Subset.refl (S ∪ P)),
    mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro l _
  apply spent_on_line _ _ (points_mono subset_union_right _)
  intro he
  obtain ⟨hl, hb⟩ := mem_filter.mp he
  have := (mem_tripleLines.mp hl).2
  have := on_sizes S P l
  have := points_mono (subset_union_left (s₂ := P)) l (B := S)
  omega

theorem chord_high : chords S P ⊆ highLines (S ∪ P) := by
  intro l hl
  obtain ⟨hh, hc⟩ := mem_filter.mp hl
  obtain ⟨ht, hb⟩ := mem_filter.mp hh
  have hs := (mem_tripleLines.mp ht).2
  have := on_sizes S P l
  exact mem_filter.mpr ⟨lines_mono subset_union_left (mem_filter.mp ht).1, by omega⟩

theorem chord_lower (hs : Dual.Spans (S ∪ P)) :
    3 + (chords S P).card ≤ (ordinaryLines (S ∪ P)).card := by
  have hh : (highLines (S ∪ P)).card ≤ Dual.lineExcess (S ∪ P) := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun l hl => by have := (mem_filter.mp hl).2; omega
  exact (Nat.add_le_add_left ((card_le_card chord_high).trans hh) 3).trans
    (Dual.ordinary_lower hs)

end Orchard.Restoration

#print axioms Orchard.Restoration.spent
#print axioms Orchard.Restoration.chord_lower
