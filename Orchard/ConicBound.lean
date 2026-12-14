import Orchard.ConicSections
import Orchard.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Global secant and exceptional-point bounds

The rough conic estimate needs only the defect budget for the original
configuration. The exceptional points on lines with at least five
originals account for at most half the rich-line pair cost.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows

variable {S A : Finset Point} {Q : Quad} {p : Point} {l : Set Point}

theorem Quad.LineFree.internal_bound (h : Q.LineFree) (hs : A ⊆ S)
    (ha : ∀ q ∈ A, Q.On q) (hp : p ∈ A) :
    A.card - 1 ≤ (S \ A).card + defectDegree S p := by
  have hb : ((A.erase p) \ defectNeighbors S p).card ≤ (S \ A).card := by
    apply mate_bound (S := S) p
    intro q hq
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hq
    obtain ⟨hne,hqm⟩ := mem_erase.mp hm
    have hc : (pointsOn S (line p q)).card = 3 := by
      by_contra he
      exact hn ((mem_defectNeighbors (hs hp)).mpr
        (mem_defectPairs.mpr ⟨hs hp,hs hqm,hne.symm,he⟩))
    obtain ⟨r,hr⟩ := Regular.third (hs hp) (hs hqm) hne.symm hc
    exact ⟨r,mem_sdiff.mpr ⟨hr.r_mem,fun h' => h.regular hr (ha _ hp) (ha _ hqm) (ha _ h')⟩,hr⟩
  have he := card_sdiff_add_card_inter (A.erase p) (defectNeighbors S p)
  rw [card_erase_of_mem hp] at he
  have hu := card_le_card (inter_subset_right (s₁ := A.erase p) (s₂ := defectNeighbors S p))
  unfold defectDegree
  omega

theorem Quad.LineFree.secants (h : Q.LineFree) (hs : A ⊆ S) (ha : ∀ q ∈ A, Q.On q) :
    A.card * (A.card-1) ≤ A.card * (S.card-A.card) + 2 * defects S := by
  have hc : ∑ _p ∈ A, (A.card-1) ≤ ∑ p ∈ A, ((S \ A).card + defectDegree S p) :=
    sum_le_sum fun _ hp => h.internal_bound hs ha hp
  rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul,
    card_sdiff_of_subset hs] at hc
  have hd : ∑ p ∈ A, defectDegree S p ≤ ∑ p ∈ S, defectDegree S p :=
    sum_le_sum_of_subset hs
  rw [sum_defectDegree] at hd
  exact hc.trans (Nat.add_le_add_left hd _)

theorem Quad.LineFree.rough (h : Q.LineFree) (hv : Violates S) :
    2 * (Q.trace S).card ≤ S.card + 8 := by
  have hs := h.secants (Q.trace_subset S) (fun _ hp => (mem_trace.mp hp).2)
  have hd := hv.budget
  have hle := Finset.card_le_card (Q.trace_subset S)
  by_contra hn
  have he := Nat.mul_le_mul_left (Q.trace S).card
    (show S.card - (Q.trace S).card + 8 ≤ (Q.trace S).card - 1 by omega)
  rw [Nat.mul_add] at he
  omega

/-- Points that can be mates on the linear factor opposite a pivot. -/
def richPoints (S : Finset Point) : Finset Point :=
  ((lines S).filter fun l => 5 ≤ (pointsOn S l).card).biUnion (pointsOn S)

/-- Points excluded from the clean exterior count. -/
def highPoints (S : Finset Point) : Finset Point :=
  (linesOfSize S 4).biUnion (pointsOn S) ∪ richPoints S

theorem rich_mem (hl : IsLine l) (hc : 5 ≤ (pointsOn S l).card)
    (hp : p ∈ S) (hpl : p ∈ l) : p ∈ richPoints S :=
  mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_lines.mpr ⟨hl,by omega⟩,hc⟩,
    mem_pointsOn.mpr ⟨hp,hpl⟩⟩

theorem high_mem (hl : IsLine l) (hc : 4 ≤ (pointsOn S l).card)
    (hp : p ∈ S) (hpl : p ∈ l) : p ∈ highPoints S := by
  apply mem_union.mpr
  by_cases h : (pointsOn S l).card = 4
  · exact Or.inl (mem_biUnion.mpr ⟨l,(mem_linesOfSize (by decide : 2 ≤ 4)).mpr ⟨hl,h⟩,
      mem_pointsOn.mpr ⟨hp,hpl⟩⟩)
  · exact Or.inr (rich_mem hl (by omega) hp hpl)

theorem richPoints_bound (S : Finset Point) : 2 * (richPoints S).card ≤ richCost S := by
  let L := (lines S).filter fun l => 5 ≤ (pointsOn S l).card
  have hc : (richPoints S).card ≤ ∑ l ∈ L, (pointsOn S l).card := card_biUnion_le
  apply (Nat.mul_le_mul_left 2 hc).trans
  rw [mul_sum]
  apply sum_le_sum
  intro l hl
  have h := (mem_filter.mp hl).2
  have hu := Nat.mul_le_mul_left (pointsOn S l).card
    (show 4 ≤ (pointsOn S l).card-1 by omega)
  have he := twice_choose_two (pointsOn S l).card
  omega

theorem highPoints_bound (S : Finset Point) :
    2 * (highPoints S).card ≤ 8 * (linesOfSize S 4).card + richCost S := by
  have hb : ((linesOfSize S 4).biUnion (pointsOn S)).card ≤
      (linesOfSize S 4).card * 4 := by
    apply card_biUnion_le_card_mul
    intro l hl
    exact ((mem_linesOfSize (by decide : 2 ≤ 4)).mp hl).2.le
  have hu := card_union_le ((linesOfSize S 4).biUnion (pointsOn S)) (richPoints S)
  have hr := richPoints_bound S
  unfold highPoints
  omega

/-- On any given pivot, exceptional mates account for at most |R|
    different partners, even across overlapping strips. -/
def unexceptional (S : Finset Point) (p : Point) (A : Finset Point) : Finset Point :=
  (A.erase p).filter fun q => ¬ ∃ r ∈ richPoints S, Regular S p q r

theorem unexceptional_bound (p : Point) (S A : Finset Point) :
    2*A.card - 2 ≤ 2*(unexceptional S p A).card + richCost S := by
  let B := A.erase p
  have hc : (B \ unexceptional S p A).card ≤ (richPoints S).card := by
    apply mate_bound (S := S) p
    intro q hq
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hq
    by_contra he
    exact hn (mem_filter.mpr ⟨hm,he⟩)
  have he := card_sdiff_add_card_eq_card
    (show unexceptional S p A ⊆ B from filter_subset _ _)
  have hb : A.card-1 ≤ B.card := by
    by_cases h : p ∈ A
    · rw [show B = A.erase p from rfl, card_erase_of_mem h]
    · rw [show B = A.erase p from rfl, erase_eq_of_notMem h]
      omega
  have hr := richPoints_bound S
  omega

end Orchard.RealRows

#print axioms Orchard.RealRows.Quad.LineFree.secants
#print axioms Orchard.RealRows.Quad.LineFree.rough
#print axioms Orchard.RealRows.highPoints_bound
#print axioms Orchard.RealRows.unexceptional_bound
