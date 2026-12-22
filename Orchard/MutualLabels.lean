import Orchard.MutualBill
import Orchard.MutualRules

/-!
# The price of an independent smooth label

A strip is assigned to the label containing its entire region.
The ten distinct partners already force uniqueness, so summing
over labels does not count any occurrence twice. The group is
constructed separately for each actual cubic.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows
open Orchard.Mutual
open Orchard.Dual (Spans)
open OrchardPlane (Form)
open ProjectiveCubic (Curve Pt affinePoint asGroup group_model medial star label)

variable {S W : Finset Point} {L : Finset (Point × Run)} {E : Finset (Point × Point)}

def onLabel (S : Finset Point) (L : Finset (Point × Run)) (W : Finset Point) :=
  L.filter fun u => u.2.Valid S u.1 ∧ u.2.region u.1 ⊆ W

def onPairs (S : Finset Point) (L : Finset (Point × Run)) (E : Finset (Point × Point))
    (W : Finset Point) := E.filter (Reciprocal S (onLabel S L W))

theorem onLabel_disjoint (S : Finset Point) (L : Finset (Point × Run)) :
    (↑(labels S 10) : Set (Finset Point)).PairwiseDisjoint (onLabel S L) := by
  intro A ha B hb hn
  apply disjoint_left.mpr
  intro u hu hv
  obtain ⟨_,hvalid,hA⟩ := mem_filter.mp hu
  have hB := (mem_filter.mp hv).2.2
  have hp : u.2.partners ⊆ A ∩ B :=
    Subset.trans (subset_union_left (s₂ := u.2.rows u.1)) (subset_inter hA hB)
  have hc := card_le_card hp
  have ht := inter_card_le (A := (⟨A,ha⟩ : Label S 10)) (B := ⟨B,hb⟩)
    (fun he => hn (congrArg Subtype.val he))
  change (A ∩ B).card ≤ 9 at ht
  rw [hvalid.card] at hc
  have := hvalid.five
  omega

theorem onLabel_count (S : Finset Point) (L : Finset (Point × Run)) :
    ∑ W ∈ labels S 10, (onLabel S L W).card ≤ L.card := by
  rw [← card_biUnion (onLabel_disjoint S L)]
  exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)

theorem onLabel_bill (hs : Spans S) (ha : W ∈ labels S 10) (hw : W.card < S.card)
    (L : Finset (Point × Run)) (E : Finset (Point × Point)) (z : ℕ) :
    3*(onPairs S L E W).card ≤ 2*z*(onLabel S L W).card+margin z W.card := by
  obtain ⟨F,hf,rfl⟩ := mem_labels.mp ha
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S \ smoothSet S F).card by
    rw [card_sdiff_of_subset (smoothSet_subset _ _)]
    omega)
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (smoothSet S F).card by have := hf.2.2; omega)
  let C : Curve := ⟨F,hf.1,hf.2.1⟩
  have hp' := (mem_smoothSet.mp hp).2
  let o : Pt C := affinePoint C p hp'.1 hp'.2
  let _ := asGroup o (medial C)
  let K := onLabel S L (smoothSet S F)
  have hl : ∀ u ∈ K, Labelled S (smoothSet S F) (star o o) (label o) u.1 u.2 := by
    intro u hu
    obtain ⟨_,hvalid,hi⟩ := mem_filter.mp hu
    exact ⟨hvalid,group_model o (medial C) S,hi⟩
  refine (mutual_rules hs hx K hl).bill (smoothSet S F) Prod.fst _ (fun u h => (hl u h).pivot)
    ?_ ?_ z
  · intro t ht
    obtain ⟨d,e,hd,he,ht,ht'⟩ := (mem_filter.mp ht).2
    exact ⟨_,hd,_,he,rfl,rfl,ht,ht'⟩
  intro t ht
  obtain ⟨_,_,_,_,⟨_,_,hu⟩,_⟩ := (mem_filter.mp ht).2
  exact hu.regular.pq

end Orchard.RealRows

#print axioms Orchard.RealRows.onLabel_count
#print axioms Orchard.RealRows.onLabel_bill
