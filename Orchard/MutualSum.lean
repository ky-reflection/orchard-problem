import Orchard.MutualLabels
import Orchard.PopulationMoment

/-!
# Summing the mutual graph price over all cubic supports

Each strip is charged at most once. The union bound for ordered
pairs incurs no disjointness condition. Only sets larger than
the reference population pay an excess.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Mutual
open Orchard.Dual (Spans)
open OrchardPlane (Form)

variable {S : Finset Point} {L : Finset (Point × Run)} {E : Finset (Point × Point)}
  {z a : ℕ}

theorem margin_labels (S : Finset Point) (z : ℕ) :
    ∑ W ∈ labels S 10, margin z W.card ≤ ∑ W ∈ labels S z, margin z W.card := by
  let T := (labels S 10).filter fun W => z ≤ W.card
  have ht : T ⊆ labels S z := by
    intro W hw
    obtain ⟨hw,hz⟩ := mem_filter.mp hw
    obtain ⟨F,hf,rfl⟩ := mem_labels.mp hw
    exact mem_labels.mpr ⟨F,⟨hf.1,hf.2.1,hz⟩,rfl⟩
  refine le_trans (le_of_eq (sum_subset (show T ⊆ labels S 10 from filter_subset _ _) ?_).symm)
    (sum_le_sum_of_subset ht)
  intro W hw hh
  exact margin_zero (le_of_not_ge (fun h => hh (mem_filter.mpr ⟨hw,h⟩)))

theorem mutual_bill (hs : Spans S)
    (hw : ∀ F : Form ℝ, F.full → F.noLine → (smoothSet S F).card < S.card)
    (he : ∀ p ∈ E, ∃ W ∈ labels S 10, Reciprocal S (onLabel S L W) p) (z : ℕ) :
    3*E.card ≤ 2*z*L.card + ∑ W ∈ labels S z, margin z W.card := by
  have hp : E ⊆ (labels S 10).biUnion (onPairs S L E) := by
    intro p hp
    obtain ⟨W,ha,hb⟩ := he p hp
    exact mem_biUnion.mpr ⟨W,ha,mem_filter.mpr ⟨hp,hb⟩⟩
  have h := Nat.mul_le_mul_left 3 ((card_le_card hp).trans card_biUnion_le)
  rw [mul_sum] at h
  have h' (W : Finset Point) (ha : W ∈ labels S 10) : W.card < S.card := by
    obtain ⟨F,hf,rfl⟩ := mem_labels.mp ha
    exact hw F hf.1 hf.2.1
  refine le_trans (h.trans (sum_le_sum (fun W ha => onLabel_bill hs ha (h' W ha) L E z))) ?_
  rw [sum_add_distrib,← mul_sum]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (onLabel_count S L)) (margin_labels S z)

theorem margin_cap {v : ℕ} (z : ℕ) (ha : v ≤ a) :
    margin z v ≤ (2*a+(a-z-2))*(v-z) := by
  rw [margin,add_mul,mul_comm (v-z-1)]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha))
    (Nat.mul_le_mul (by omega) (by omega))

theorem sum_margin (hn : 0 < S.card) (hz : 9*S.card ≤ z^2) (ha : a ≤ z+18)
    (hb : ∀ F : Form ℝ, F.full → F.noLine → (smoothSet S F).card ≤ a) :
    ∑ W ∈ labels S z, margin z W.card ≤ (2*a+(a-z-2))*(S.card/2) := by
  have h (W : Finset Point) (hw : W ∈ labels S z) : W.card ≤ a := by
    obtain ⟨F,hf,rfl⟩ := mem_labels.mp hw
    exact hb _ hf.1 hf.2.1
  have hp := population_excess hn hz (fun W hw => (h W hw).trans ha)
  refine le_trans (sum_le_sum (fun W hw => margin_cap z (h W hw))) ?_
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (by omega)

theorem mutual_population (hs : Spans S) (hn : a < S.card)
    (hz : 9*S.card ≤ z^2) (ha : a ≤ z+18)
    (hb : ∀ F : Form ℝ, F.full → F.noLine → (smoothSet S F).card ≤ a)
    (he : ∀ p ∈ E, ∃ W ∈ labels S 10, Reciprocal S (onLabel S L W) p) :
    3*E.card ≤ 2*z*L.card+(2*a+(a-z-2))*(S.card/2) :=
  (mutual_bill hs (fun F hf hl => lt_of_le_of_lt (hb F hf hl) hn) he z).trans
    (Nat.add_le_add_left (sum_margin (by omega) hz ha hb) _)

end Orchard.RealRows

#print axioms Orchard.RealRows.mutual_bill
#print axioms Orchard.RealRows.sum_margin
#print axioms Orchard.RealRows.mutual_population
