import Orchard.ArcBudget
import Orchard.RestorePairs
import Orchard.RestoreTangents
import Orchard.GroupBudget

/-!
# Actual triples with two retained originals

Each off-diagonal completion failure on an exact line uses one
exterior original and the line belongs to the two-point class.
For a fixed exterior point these lines form a matching. We retain
the parity improvement when the labelled subset has odd size.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

open Restoration

variable {S W V : Finset Point} {p q E : Point}

theorem incident_ordinary_matching (he : E ∉ W) :
    2 * (incidentLines W E 2).card ≤ W.card - W.card % 2 := by
  have hs := incident_partition (mem_insert_self E W)
  rw [show 3 = 2+1 by rfl, incidentLines_insert he (by decide), card_insert_of_notMem he] at hs
  omega

theorem twos_witness (hw : W ⊆ S) {l : Set Point} (hl : l ∈ twos S W) :
    ∃ E ∈ S \ W, l ∈ incidentLines W E 2 := by
  obtain ⟨ht, h₂⟩ := mem_filter.mp hl
  rw [inter_eq_right.mpr hw] at h₂
  obtain ⟨hi, h₃⟩ := mem_tripleLines.mp ht
  have hn : ¬ pointsOn S l ⊆ pointsOn W l := fun h => by have := card_le_card h; omega
  obtain ⟨E, he, hn⟩ := not_subset.mp hn
  obtain ⟨he, hel⟩ := mem_pointsOn.mp he
  exact ⟨E, mem_sdiff.mpr ⟨he, fun hh => hn (mem_pointsOn.mpr ⟨hh,hel⟩)⟩,
    (mem_incidentLines (by decide)).mpr ⟨⟨hi, h₂⟩, hel⟩⟩

theorem twos_matching (hw : W ⊆ S)
    (hex : ∀ E ∈ S \ W, (incidentLines W E 2).Nonempty → E ∈ V) :
    2 * (twos S W).card ≤ V.card * (W.card - W.card % 2) := by
  let U := V \ W
  have hs : twos S W ⊆ U.biUnion fun E => incidentLines W E 2 := by
    intro l hl
    obtain ⟨E,he,hm⟩ := twos_witness hw hl
    exact mem_biUnion.mpr ⟨E, mem_sdiff.mpr ⟨hex E he ⟨l,hm⟩, (mem_sdiff.mp he).2⟩, hm⟩
  have ht := Nat.mul_le_mul_left 2 ((card_le_card hs).trans card_biUnion_le)
  rw [mul_sum] at ht
  refine ht.trans ?_
  calc
    _ ≤ ∑ _ ∈ U, (W.card - W.card % 2) :=
      sum_le_sum fun _ he => incident_ordinary_matching (mem_sdiff.mp he).2
    _ = U.card * (W.card - W.card % 2) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {κ : G} {g : Point → G}

namespace GroupModel

variable (h : GroupModel W κ g)
include h

theorem failure_exterior (hs : W ⊆ S) {a : G × G}
    (ha : a ∈ offFailures κ (W.image g) (labelledDefects S W g)) :
    ∃ p ∈ W, ∃ q ∈ W, a = (g p,g q) ∧ p ≠ q ∧ line p q ∈ twos S W ∧
      ∃ E ∈ S \ W, remaining S p E = q := by
  obtain ⟨hh, hn, hd⟩ := mem_filter.mp ha
  obtain ⟨hp,hq,hfail⟩ := mem_missingPairs.mp hh
  obtain ⟨p,hp,he⟩ := mem_image.mp hp
  obtain ⟨q,hq,hf⟩ := mem_image.mp hq
  have heq : a = (g p,g q) := Prod.ext he.symm hf.symm
  have hpq : p ≠ q := fun e => hn (he.symm.trans ((congrArg g e).trans hf))
  have ht : line p q ∈ tripleLines S := by
    by_contra hbad
    have hx : (p,q) ∈ defectPairs S :=
      mem_filter.mpr ⟨mem_offDiag.mpr ⟨hs hp, hs hq, hpq⟩, hbad⟩
    exact hd (mem_image.mpr ⟨(p,q), mem_defectBlock.mpr ⟨hx,hp,hq⟩, heq.symm⟩)
  obtain ⟨E,hE,hEp,hEq,hEl,hle⟩ := third_point (hs hp) (hs hq) hpq ht
  have hout : E ∉ W := by
    intro hw
    apply hfail
    rw [← he, ← hf, (h.rule hp hq hw hpq hEp hEq).mp hEl]
    exact mem_image_of_mem _ hw
  refine ⟨p,hp,q,hq,heq,hpq,mem_filter.mpr ⟨ht, ?_⟩, E,mem_sdiff.mpr ⟨hE,hout⟩, ?_⟩
  · rw [inter_eq_right.mpr hs]
    have h₂ : 2 ≤ (pointsOn W (line p q)).card :=
      one_lt_card.mpr ⟨p, mem_pointsOn.mpr ⟨hp,left_mem_line _ _⟩,
        q, mem_pointsOn.mpr ⟨hq,right_mem_line _ _⟩, hpq⟩
    have h₃ := points_mono hs (line p q)
    rw [(mem_tripleLines.mp ht).2] at h₃
    have hn' : (pointsOn W (line p q)).card ≠ 3 := fun h₃' =>
      hfail (by
        rw [← he, ← hf]
        exact (mem_completionPairs.mp ((h.triple_iff hp hq hpq).mp
          (mem_tripleLines.mpr ⟨⟨_,_,hpq,rfl⟩,h₃'⟩))).2.2.1)
    omega
  · have hl := line_unique (mem_tripleLines.mp ht).1 (left_mem_line _ _) hEl hEp.symm
    apply remaining_eq hpq.symm hEq.symm
    rw [← hl, hle]
    ext x
    simp only [mem_insert, mem_singleton, or_comm (a := x = q) (b := x = E)]

theorem offFailures_row (hs : W ⊆ S) (hp : p ∈ W) :
    (defectRow (offFailures κ (W.image g) (labelledDefects S W g)) (g p)).card ≤
      (S \ W).card := by
  have ht : defectRow (offFailures κ (W.image g) (labelledDefects S W g)) (g p) ⊆
      (S \ W).image fun E => (g p, g (remaining S p E)) := by
    intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    obtain ⟨x,hx,y,_,rfl,_,_,E,hE,hq⟩ := h.failure_exterior hs ha
    have hx' := h.inj hx hp he
    subst x
    exact mem_image.mpr ⟨E,hE,by rw [hq]⟩
  exact (card_le_card ht).trans card_image_le

theorem offFailures_twos (hs : W ⊆ S) :
    (offFailures κ (W.image g) (labelledDefects S W g)).card ≤ 2 * (twos S W).card := by
  have ht : offFailures κ (W.image g) (labelledDefects S W g) ⊆
      (linePairs W (twos S W)).image fun a => (g a.1,g a.2) := by
    intro a ha
    obtain ⟨p,hp,q,hq,he,hpq,hl,_⟩ := h.failure_exterior hs ha
    exact mem_image.mpr ⟨(p,q), mem_linePairs.mpr ⟨hp,hq,hpq,hl⟩, he.symm⟩
  refine ((card_le_card ht).trans card_image_le).trans_eq ?_
  rw [card_linePairs W (L := twos S W)
    (fun _ hl => (mem_tripleLines.mp (mem_filter.mp hl).1).1), Nat.mul_comm]
  apply sum_const_nat
  intro l hl
  have he := (mem_filter.mp hl).2
  rw [inter_eq_right.mpr hs] at he
  rw [he]

end GroupModel
end Orchard

#print axioms Orchard.incident_ordinary_matching
#print axioms Orchard.twos_matching
#print axioms Orchard.GroupModel.offFailures_row
#print axioms Orchard.GroupModel.offFailures_twos
