import Orchard.RegularSectors

/-!
# The two possible bases of a triangle at a triple vertex

Fix two supports through a regular vertex. Each distinct base of
a triangular sector accounts for two antipodal chambers. The
four-sector bound leaves at most two different bases.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.Dual
open RealRows (Regular)

def IsBase (S : Finset Point) (p q x : Point) : Prop := ∃ A, Face S A p q x

def baseRegions (S : Finset Point) (p q x : Point) :=
  (chambers S).filter fun A => Face S A p q x

variable {S A : Finset Point} {p q r x y z : Point}

theorem IsBase.swap (h : IsBase S p q x) : IsBase S q p x := by
  obtain ⟨A,h⟩ := h
  exact ⟨A,h.cycle.swap⟩

theorem baseRegions_disjoint (h : x ≠ y) :
    Disjoint (baseRegions S p q x) (baseRegions S p q y) := by
  apply disjoint_left.mpr
  intro A hx hy
  have f := (mem_filter.mp hx).2
  have g := (mem_filter.mp hy).2
  exact h (f.tri.unique f.first f.second f.pq f.third f.pr.symm f.qr.symm
    g.third g.pr.symm g.qr.symm)

theorem IsBase.two (h : IsBase S p q x) : 2 ≤ (baseRegions S p q x).card := by
  obtain ⟨A,f⟩ := h
  have ha : A ∈ baseRegions S p q x := mem_filter.mpr ⟨f.tri.1,f⟩
  have he : A ≠ S \ A := by
    have hp := sides_subset _ _ f.first
    intro eq
    have hh := Finset.ext_iff.mp eq p
    rw [mem_sdiff] at hh
    tauto
  have hb : S \ A ∈ baseRegions S p q x := by
    have g := f.tri.antipode
    exact mem_filter.mpr ⟨g.1,g,antipode_side f.tri.1 f.first,antipode_side f.tri.1 f.second,
      antipode_side f.tri.1 f.third,f.pq,f.pr,f.qr⟩
  exact one_lt_card.mpr ⟨A,ha,S \ A,hb,he⟩

theorem baseRegions_subset (h : Regular S p q r) (x : Point) :
    baseRegions S p q x ⊆ regularSectors S r (line p q) := by
  intro A ha
  obtain ⟨hm,f⟩ := mem_filter.mp ha
  exact regular_sector h hm f.first f.second (f.tri.touches f.first f.second f.pq)

theorem IsBase.pair (hs : Spans S) (h : Regular S p q r)
    (hx : IsBase S p q x) (hy : IsBase S p q y) (hne : x ≠ y)
    (hz : IsBase S p q z) : z = x ∨ z = y := by
  by_contra! he
  have hd : Disjoint (baseRegions S p q x ∪ baseRegions S p q y) (baseRegions S p q z) :=
    disjoint_union_left.mpr ⟨baseRegions_disjoint he.1.symm,baseRegions_disjoint he.2.symm⟩
  have hu := card_le_card (union_subset (union_subset (baseRegions_subset h x)
    (baseRegions_subset h y)) (baseRegions_subset h z))
  rw [card_union_of_disjoint hd,card_union_of_disjoint (baseRegions_disjoint hne)] at hu
  have hc := regularSectors_le hs (mem_tripleLines.mpr ⟨h.isLine,h.card⟩)
    (mem_pointsOn.mpr ⟨h.r_mem,h.col⟩)
  have := hx.two
  have := hy.two
  have := hz.two
  omega

end Orchard.Dual

#print axioms Orchard.Dual.IsBase.pair
