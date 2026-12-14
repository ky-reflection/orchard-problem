import Orchard.RestorePairs
import Orchard.RestoreTangents
import Orchard.SpectrumUpper

/-!
# Geometric restoration bounds for one real configuration

The original configuration S and the restored coset P may be in a
common new chart. The witness records their sizes, the labels of P
and their common points. All line and chord counts are derived here.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Restoration

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {S P : Finset Point} {g : Point → G} {κ : G}
  {A C : Finset G} {k : ℕ} {D : Finset (G × G)}

structure Witness (S P : Finset Point) (κ : G) (g : Point → G) (A C : Finset G) (k : ℕ) : Prop where
  model : GroupModel P κ g
  full : P.image g = C
  common : (S ∩ P).image g = A ∩ C
  size : S.card = A.card+k

theorem spans_union (P : Finset Point) (hv : Violates S) : Dual.Spans (S ∪ P) := by
  have hn : 4 ≤ S.card := by have := hv.budget; split at this <;> omega
  have ht : 0 < triples S := lt_of_le_of_lt (Nat.zero_le _) hv
  obtain ⟨a,ha,b,hb,c,hc,hab,hh⟩ := Dual.spans_of_triple hn ht
  exact ⟨a,mem_union_left _ ha,b,mem_union_left _ hb,c,mem_union_left _ hc,hab,hh⟩

namespace Witness

variable (h : Witness S P κ g A C k)
include h

theorem full_card : P.card = C.card := h.model.card_labels.symm.trans (congrArg card h.full)

theorem common_card : (S ∩ P).card = (A ∩ C).card :=
  (h.model.restrict inter_subset_right).card_labels.symm.trans (congrArg card h.common)

theorem outside_card : (S \ P).card = k + (A \ C).card := by
  have ht := card_sdiff_add_card_inter S P
  rw [h.common_card, h.size] at ht
  have := card_sdiff_add_card_inter A C
  omega

theorem holes_card : (P \ S).card = (C \ A).card := by
  have ht := card_sdiff_add_card_inter P S
  rw [inter_comm, h.common_card, h.full_card] at ht
  have hu := card_sdiff_add_card_inter C A
  rw [inter_comm] at hu
  omega

theorem inner_count : 6 * (inner S P).card ≤ (completionPairs κ (A ∩ C)).card := by
  have ht := (h.model.restrict inter_subset_right (U := S ∩ P)).count
  rw [h.common] at ht
  exact (Nat.mul_le_mul_left 6 (inner_le S P)).trans_eq ht

theorem ordinary (hc : CompletionClosed κ C) : (ordinaryLines P).card ≤ C.card :=
  (ordinary_closed h.model (by rw [h.full]; exact hc)).trans_eq h.full_card

theorem tangents (hc : CompletionClosed κ C) :
    (twos S P).card + (flexes κ (A ∩ C)).card ≤
      (chords S P).card + (tangentPoints κ (A ∩ C)).card := by
  have ht := twos_chords S h.model (by rw [h.full]; exact hc)
  rwa [h.common] at ht

theorem quarter (hc : CompletionClosed κ C) (hv : Violates S) :
    RestoredCounts κ A C k (triples S) := by
  refine ⟨(outer S P).card, (chords S P).card, (ordinaryLines (S ∪ P)).card, ?_, ?_, ?_,
    chord_lower (spans_union P hv)⟩
  · have hi := h.inner_count
    rw [card_completionPairs_eq_six] at hi
    rw [triples_split S P]
    omega
  · have he := exterior_pairs S P
    rw [h.outside_card, pairs] at he
    have := h.tangents hc
    omega
  · have he := ordinary_upper S P
    rw [h.outside_card, h.full_card, pairs] at he
    have := h.ordinary hc
    rw [mul_add, mul_one]
    omega

theorem spectrum (hc : CompletionClosed κ C) (hv : Violates S)
    (hd : (defectBlock S (S ∩ P) (S ∩ P)).card =
      (D ∩ ((A ∩ C) ×ˢ (A ∩ C))).card) :
    SpectrumCounts κ A C k D := by
  refine ⟨(twos S P).card, (chords S P).card, (ordinaryLines (S ∪ P)).card, ?_,
    h.tangents hc, ?_, chord_lower (spans_union P hv)⟩
  · have hi := internal_pairs S P
    rw [h.common_card, hd, pairs] at hi
    have := h.inner_count
    omega
  · have hs := spectrum_upper P hv
    rw [h.outside_card, h.holes_card, hd, h.size] at hs
    have := h.ordinary hc
    omega

end Witness
end Orchard.Restoration

#print axioms Orchard.Restoration.spans_union
#print axioms Orchard.Restoration.Witness.quarter
#print axioms Orchard.Restoration.Witness.spectrum
