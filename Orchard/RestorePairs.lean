import Orchard.RestoreLines
import Orchard.Cuts

/-!
# Restricting the original exact triples to retained points

All line sizes use the original configuration when identifying
defective pairs. The disjoint partition counts the original triples
and the original ordered pairs with both endpoints in the coset.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Restoration

variable {S P B : Finset Point}

theorem inner_le (S P : Finset Point) : (inner S P).card ≤ triples (S ∩ P) := by
  apply card_le_card
  intro l hl
  obtain ⟨hl, hc⟩ := mem_filter.mp hl
  exact mem_tripleLines.mpr ⟨(mem_tripleLines.mp hl).1, hc⟩

theorem triples_split (S P : Finset Point) :
    triples S = (inner S P).card + (outer S P).card := by
  have he : outer S P = (tripleLines S).filter fun l => ¬ (pointsOn (S ∩ P) l).card = 3 := by
    apply filter_congr
    intro l hl
    have := (mem_tripleLines.mp hl).2
    have := points_mono (show S ∩ P ⊆ S from inter_subset_left) l
    omega
  rw [he]
  exact (card_filter_add_card_filter_not _).symm

theorem twos_le (S P : Finset Point) : (twos S P).card ≤ (outer S P).card := by
  apply card_le_card
  intro l hl
  obtain ⟨hl, he⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨hl, by omega⟩

theorem chords_le (S P : Finset Point) : (chords S P).card ≤ (twos S P).card :=
  card_le_card (filter_subset _ _)

theorem pair_split (hs : B ⊆ S) :
    pairs B.card = (linePairs B (tripleLines S)).card + (defectBlock S B B).card := by
  have he : defectBlock S B B =
      B.offDiag.filter fun a => line a.1 a.2 ∉ tripleLines S := by
    ext a
    rw [mem_defectBlock, defectPairs, mem_filter, mem_offDiag, mem_filter, mem_offDiag]
    exact ⟨fun h => ⟨⟨h.2.1, h.2.2, h.1.1.2.2⟩, h.1.2⟩,
      fun h => ⟨⟨⟨hs h.1.1, hs h.1.2.1, h.1.2.2⟩,h.2⟩,h.1.1,h.1.2.1⟩⟩
  rw [he, linePairs, card_filter_add_card_filter_not, offDiag_card, pairs, Nat.mul_sub_one]

theorem internal_pairs (S P : Finset Point) :
    pairs (S ∩ P).card = 6*(inner S P).card + 2*(twos S P).card +
      (defectBlock S (S ∩ P) (S ∩ P)).card := by
  have hb : S ∩ P ⊆ S := inter_subset_left
  rw [pair_split hb, card_linePairs _ (fun _ hl => (mem_tripleLines.mp hl).1),
    card_on (show inner S P ⊆ tripleLines S from filter_subset _ _),
    card_on (show twos S P ⊆ tripleLines S from filter_subset _ _),
    mul_sum, mul_sum, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro l hl
  simp only [inner, twos, mem_filter, hl, true_and]
  have ht := (points_mono hb l).trans_eq (mem_tripleLines.mp hl).2
  rcases (show (pointsOn (S ∩ P) l).card = 0 ∨ (pointsOn (S ∩ P) l).card = 1 ∨
      (pointsOn (S ∩ P) l).card = 2 ∨ (pointsOn (S ∩ P) l).card = 3 by omega)
    with h | h | h | h <;> rw [h] <;> decide

theorem exterior_pairs (S P : Finset Point) :
    2 * (outer S P).card ≤ 2 * (twos S P).card + pairs (S \ P).card := by
  let B := S \ P
  have hs : B ⊆ S := sdiff_subset
  have ht : (linePairs B (tripleLines S)).card ≤ pairs B.card := by
    rw [pair_split hs]
    omega
  refine le_trans ?_ (Nat.add_le_add_left ht _)
  rw [card_on (show outer S P ⊆ tripleLines S from filter_subset _ _),
    card_on (show twos S P ⊆ tripleLines S from filter_subset _ _),
    card_linePairs _ (fun _ hl => (mem_tripleLines.mp hl).1), mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro l hl
  have hsize : (pointsOn B l).card + (pointsOn (S ∩ P) l).card = 3 := by
    have hb : pointsOn B l = pointsOn S l \ pointsOn P l := by
      ext p
      simp only [B, mem_pointsOn, mem_sdiff]
      tauto
    have hi : pointsOn (S ∩ P) l = pointsOn S l ∩ pointsOn P l := by
      ext p
      simp only [mem_pointsOn, mem_inter]
      tauto
    rw [hb, hi, card_sdiff_add_card_inter, (mem_tripleLines.mp hl).2]
  simp only [outer, twos, mem_filter, hl, true_and]
  by_cases h₁ : 2 ≤ (pointsOn B l).card
  · have : 2 ≤ (pointsOn B l).card * ((pointsOn B l).card - 1) := pairs_mono h₁
    split_ifs <;> omega
  split_ifs <;> omega

theorem union_card (S P : Finset Point) :
    (S ∪ P).card = P.card + (S \ P).card := by
  have := card_union_add_card_inter S P
  have := card_sdiff_add_card_inter S P
  omega

theorem ordinary_upper (S P : Finset Point) :
    2 * (ordinaryLines (S ∪ P)).card + 6 * (outer S P).card ≤
      2 * (ordinaryLines P).card + 2 * P.card * (S \ P).card + pairs (S \ P).card := by
  have h := spent S P
  rw [union_card, pairs_add] at h
  omega

theorem spectrum_upper (P : Finset Point) (hv : Violates S) :
    2 * (ordinaryLines (S ∪ P)).card + (defectBlock S (S ∩ P) (S ∩ P)).card +
      2 * (chords S P).card + 8 ≤
      2 * S.card + 2 * (ordinaryLines P).card + 2 * ((P \ S).card * (S \ P).card) := by
  have hp := ordinary_upper S P
  have hi := internal_pairs S P
  have hs := triples_split S P
  have ht := chords_le S P
  have hv' : 2 * defects S + 8 ≤ 2 * S.card := by have := hv.budget; split at this <;> omega
  have he : 6 * triples S + 2 * defects S = pairs S.card := pair_equation S
  have hS : S.card = (S ∩ P).card + (S \ P).card :=
    (Nat.add_comm _ _).trans (card_sdiff_add_card_inter S P) |>.symm
  have hP : P.card = (S ∩ P).card + (P \ S).card := by
    rw [inter_comm]
    exact ((Nat.add_comm _ _).trans (card_sdiff_add_card_inter P S)).symm
  rw [hS, pairs_add] at he
  rw [hP, Nat.mul_add, Nat.add_mul, Nat.mul_assoc 2 (P \ S).card] at hp
  omega

end Orchard.Restoration

#print axioms Orchard.Restoration.triples_split
#print axioms Orchard.Restoration.internal_pairs
#print axioms Orchard.Restoration.exterior_pairs
#print axioms Orchard.Restoration.ordinary_upper
#print axioms Orchard.Restoration.spectrum_upper
