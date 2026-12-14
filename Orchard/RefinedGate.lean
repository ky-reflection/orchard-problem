import Orchard.DualRefined
import Orchard.GateAntipode

/-!
# Testing outer turns only from good intermediate triangles

The next central gap will certify that a triangular first turn on the
chosen side is good. Consequently an obstruction at the second turn
is charged only if its source chamber is good.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

variable {S A : Finset Point} {p x : Point} {l : Set Point}

def RefinedOuter (S A : Finset Point) (p : Point) (l : Set Point) : Prop :=
  ∀ x ∈ sides S A, x ≠ p → x ∈ l → Good S (flip A x) →
    ∀ y ∈ sides S A, y ≠ p → y ≠ x → ∀ u, Regular S x y u →
      let C := flip (flip A x) u
      Good S C ∧ ∀ z ∈ sides S C, z ≠ u → z ≠ y → Tri S (flip C z)

def RefinedGate (S A : Finset Point) (p : Point) (l : Set Point) : Prop :=
  Good S A ∧ Good S (flip A p) ∧ RightTri S A p l ∧
    RightTri S (flip A p) p l ∧ RefinedOuter S A p l

def refinedGateLoad (S A : Finset Point) (p : Point) : ℕ :=
  if Good S A ∧ Good S (flip A p) then
    (((sides S A).erase p).filter fun x => ¬ RefinedGate S A p (line p x)).card
  else 2

def refinedLoadAt (S : Finset Point) (p : Point) : ℕ :=
  ∑ A ∈ (chambers S).filter (fun A => p ∈ sides S A), refinedGateLoad S A p

theorem passing_refined (hs : Spans S) (hf : (A,p,x) ∈ flags S)
    (hn : (A,p,x) ∉ blockedRefined S) : RefinedOuter S A p (line p x) := by
  obtain ⟨ht,hp,hx,hpx⟩ := mem_flags.mp hf
  intro a ha hap hal hGood b hb hbp hba u hu
  have he := ht.same hs hp hx hpx ha hap hal
  subst a
  let B := flip A x
  let C := flip B u
  have hB : Tri S B := hGood.1
  have hxu := ht.rotate hx hb hu
  have hf' : (B,x,u) ∈ flags S := mem_flags.mpr ⟨hB,flip_side hx,hxu,hu.pr⟩
  have hpass : Pass S (A,p,x) (B,x,u) :=
    ⟨rfl,rfl,b,⟨ht,hp,hx,hb,hpx,hbp.symm,hba.symm⟩,hu⟩
  have hC : Good S C := by
    by_contra he
    have hm : C ∈ failed S 0 := mem_filter.mpr ⟨flip_chamber hxu,he⟩
    have hh : (B,x,u) ∈ enteringGood S (failed S 0) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hf',hm⟩,hGood⟩
    exact hn (mem_union_right _ (mem_union_left _
      (mem_filter.mpr ⟨hf,_,hh,hpass⟩)))
  refine ⟨hC,?_⟩
  intro z hz hzu hzb
  have hf'' : (C,u,z) ∈ flags S := mem_flags.mpr ⟨hC.1,flip_side hxu,hz,hzu.symm⟩
  have hpass' := next_turn hB (flip_side hx) hxu hu hC hz hzu hzb
  apply crossing_tri hs hf''
  intro hh
  have hh' : (B,x,u) ∈ predecessors S (enteringGood S (nontriangles S)) :=
    mem_filter.mpr ⟨hf',_,mem_filter.mpr ⟨hh,hC⟩,hpass'⟩
  exact hn (mem_union_right _ (mem_union_right _
    (mem_filter.mpr ⟨hf,_,hh',hpass⟩)))

theorem refined_gate_of_open (hs : Spans S) (hf : (A,p,x) ∈ flags S) (ha : Good S A)
    (hb : Good S (flip A p)) (hn : (A,p,x) ∉ blockedRefined S) :
    RefinedGate S A p (line p x) := by
  obtain ⟨ht,hp,hx,hpx⟩ := mem_flags.mp hf
  have hg := ha
  refine ⟨ha,hb,?_,?_,passing_refined hs hf hn⟩
  · intro a ha hap hal
    rw [ht.same hs hp hx hpx ha hap hal]
    exact crossing_tri hs hf fun h => hn (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,hg⟩)))
  · intro a ha hap hal
    obtain ⟨t,hr⟩ := Regular.third (sides_subset _ _ hp) (sides_subset _ _ hx)
      hpx (hg.2 _ hp _ hx hpx)
    have ht' := ht.rotate hp hx hr
    have he := line_unique (l := line p x) ⟨p,x,hpx,rfl⟩ (left_mem_line _ _)
      (show t ∈ line p x from hr.col) hr.pr
    rw [he] at hal
    rw [hb.1.same hs (flip_side hp) ht' hr.pr ha hap hal]
    have hf' : (flip A p,p,t) ∈ flags S := mem_flags.mpr ⟨hb.1,flip_side hp,ht',hr.pr⟩
    exact crossing_tri hs hf' fun h => hn (mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨hf,t,hr,mem_filter.mpr ⟨h,hb⟩⟩)))

end Orchard.Dual

#print axioms Orchard.Dual.passing_refined
#print axioms Orchard.Dual.refined_gate_of_open
