import Orchard.GridTotal
import Orchard.ArcUpper

/-!
# From real grid directions to the fibre scan

Every exact triple with two retained points has a third original off
the cubic. An original at a singular point cannot contribute. At
each exterior point all directions carrying at least two sites of the
closed grid are counted, with no requirement on the third site.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.ProjectiveCubic
open RealRows Restoration

variable {C : Curve} {S : Finset Point} {P : Finset (Pt C)}
  {p q E : Point} {l : Set Point}

def gridDirection (E : Point) (r : Pt C) : Set Point := Homogeneous.chord E r.rep

def gridMarks (P : Finset (Pt C)) (E : Point) : Finset (Set Point) :=
  if C.F.value E.1 E.2 = 0 then ∅ else gridDirections P (gridDirection E)

theorem grid_secant (o : Pt C) (hE : E ∈ S \ smoothSet S C.F)
    (hp : p ∈ smoothSet S C.F) (hq : q ∈ smoothSet S C.F)
    (hpq : p ≠ q) (hl : IsLine l) (hpl : p ∈ l) (hql : q ∈ l) (hEl : E ∈ l) :
    C.F.value E.1 E.2 ≠ 0 ∧ gridDirection E (label o p) = l ∧
      gridDirection E (label o q) = l := by
  have hep : E ≠ p := fun h => (mem_sdiff.mp hE).2 (h.symm ▸ hp)
  have heq : E ≠ q := fun h => (mem_sdiff.mp hE).2 (h.symm ▸ hq)
  have hn : C.F.value E.1 E.2 ≠ 0 := by
    intro hz
    have hq' := (line_unique hl hEl hpl hep) ▸ hql
    have ht := third_transverse C.noLine hep hz (mem_smoothSet.mp hp).2.1
      (mem_smoothSet.mp hq).2.1 hq' heq.symm hpq.symm
    exact ht (direction_zero (fun hs => (mem_sdiff.mp hE).2
      (mem_smoothSet.mpr ⟨(mem_sdiff.mp hE).1,hz,hs⟩)) p)
  rw [line_unique hl hpl hql hpq] at hEl ⊢
  exact ⟨hn,(Homogeneous.chord_eq (label o p).normal.valid
    (exterior_independent hE _) hpq hEl (by rw [label_rep o hp,det_repeat_outer])).symm,
    (Homogeneous.chord_eq (label o q).normal.valid
    (exterior_independent hE _) hpq hEl (by rw [label_rep o hq,det_repeat_right])).symm⟩

theorem grid_cover (o : Pt C) (hm : Medial C) (S : Finset Point) :
    letI := asGroup o hm
    CompletionClosed (star o o) P →
    twos S (retained (smoothSet S C.F) (label o) P) ⊆
      (S \ smoothSet S C.F).biUnion (gridMarks P) := by
  let _ := asGroup o hm
  intro hc l hl
  have hs := (retained_subset (smoothSet S C.F) (label o) P).trans (smoothSet_subset S C.F)
  obtain ⟨E,he,hi⟩ := twos_witness hs hl
  have he' : E ∈ S \ smoothSet S C.F := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,fun hw => ?_⟩
    have hh := (group_model o hm S).outlier_lines hc
      (E := E) (mem_sdiff.mpr ⟨hw,(mem_sdiff.mp he).2⟩)
    exact notMem_empty _ (hh ▸ hi)
  obtain ⟨⟨hl,hcard⟩,hel⟩ := (mem_incidentLines (by decide : 2 ≤ 2)).mp hi
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1 < (pointsOn
    (retained (smoothSet S C.F) (label o) P) l).card by omega)
  obtain ⟨hp,hpl⟩ := mem_pointsOn.mp hp
  obtain ⟨hq,hql⟩ := mem_pointsOn.mp hq
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  obtain ⟨hz,h₁,h₂⟩ := grid_secant o he' hp hq hpq hl hpl hql hel
  refine mem_biUnion.mpr ⟨E,he',?_⟩
  rw [gridMarks,ite_eq_right hz,mem_gridDirections]
  exact ⟨_,hp',_,hq',fun heq => hpq (label_inj o S hp hq heq),h₁,h₂⟩

/-- Separate the geometric tasks into ordering the visible real
roots and bounding overlaps with translated chords. -/
def GridGeometry (κ : Pt C) [AddCommGroup (Pt C)] (P : Finset (Pt C)) (E : Point) : Prop :=
  (∃ p : GridWalk P (gridDirection E), p.Separated κ) ∧
    GridIntersections P (gridDirection E)

theorem grid_sum [AddCommGroup (Pt C)] {κ : Pt C} {t : ℕ}
    (hc : CompletionClosed κ P) (ht : 3*t ≤ P.card)
    (hp : ∀ E ∈ S \ smoothSet S C.F, C.F.value E.1 E.2 ≠ 0 →
      (gridDirections P (gridDirection E)).Nonempty → GridGeometry κ P E) :
    GridTotal P.card (S \ smoothSet S C.F).card t
      (∑ E ∈ S \ smoothSet S C.F, ((gridMarks P E).card:ℤ)) := by
  apply GridTotal.family
  intro E hE
  unfold gridMarks
  split
  · rw [card_empty,Nat.cast_zero]
    exact GridTotal.none _ _ (Int.natCast_nonneg _)
  rename_i hn
  rcases (gridDirections P (gridDirection E)).eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero]
    exact GridTotal.none _ _ (Int.natCast_nonneg _)
  obtain ⟨⟨p,hs⟩,hr⟩ := hp _ hE hn he
  exact p.total hc hs hr ht

end Orchard.ProjectiveCubic

#print axioms Orchard.ProjectiveCubic.grid_secant
#print axioms Orchard.ProjectiveCubic.grid_cover
#print axioms Orchard.ProjectiveCubic.grid_sum
