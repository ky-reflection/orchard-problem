import Orchard.DualEntering
import Orchard.GateLoad

/-!
# Failed directional tests arise from ordered turns

For triangles with a good chamber on each side of the pivot, a
failure is witnessed by a nontriangular first turn on either side,
a bad second chamber, or a nontriangular third turn on the chosen side.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular)

variable {S A : Finset Point} {p x y r : Point}

theorem Tri.same (h : Tri S A) (hs : Spans S) (hp : p ∈ sides S A)
    (hx : x ∈ sides S A) (hne : p ≠ x) (hr : r ∈ sides S A) (hrp : r ≠ p)
    (hl : r ∈ line p x) : r = x := by
  by_contra he
  exact (Face.outside ⟨h,hp,hx,hr,hne,hrp.symm,Ne.symm he⟩ hs) hl

theorem crossing_tri (hs : Spans S) (hf : (A,p,x) ∈ flags S)
    (hn : (A,p,x) ∉ entering S (nontriangles S)) : Tri S (flip A x) := by
  have hc := flip_chamber (mem_flags.mp hf).2.2.1
  have h₁ := hs.sides hc
  have h₂ : ¬ 4 ≤ (sides S (flip A x)).card := fun h =>
    hn (mem_filter.mpr ⟨hf,mem_filter.mpr ⟨hc,h⟩⟩)
  exact ⟨hc,by omega⟩

theorem passing_outer (hs : Spans S) (hf : (A,p,x) ∈ flags S)
    (hn : (A,p,x) ∉ blocked S) : OuterStep S A p (line p x) := by
  obtain ⟨ht,hp,hx,hpx⟩ := mem_flags.mp hf
  intro a ha hap hal b hb hbp hba u hu
  have he := ht.same hs hp hx hpx ha hap hal
  subst a
  have h₁ : (A,p,x) ∉ entering S (nontriangles S) :=
    fun h => hn (mem_union_left _ (mem_union_left _ h))
  let B := flip A x
  let C := flip B u
  have hB : Tri S B := crossing_tri hs hf h₁
  have hxu := ht.rotate hx hb hu
  have hf' : (B,x,u) ∈ flags S := mem_flags.mpr ⟨hB,flip_side hx,hxu,hu.pr⟩
  have hpass : Pass S (A,p,x) (B,x,u) :=
    ⟨rfl,rfl,b,⟨ht,hp,hx,hb,hpx,hbp.symm,hba.symm⟩,hu⟩
  have hC : Good S C := by
    by_contra he
    have hm : C ∈ failed S 0 := mem_filter.mpr ⟨flip_chamber hxu,he⟩
    have hh : (B,x,u) ∈ entering S (failed S 0) := mem_filter.mpr ⟨hf',hm⟩
    exact hn (mem_union_right _ (mem_union_left _
      (mem_filter.mpr ⟨hf,_,hh,hpass⟩)))
  refine ⟨hC,?_⟩
  intro z hz hzu hzb
  have hf'' : (C,u,z) ∈ flags S := mem_flags.mpr ⟨hC.1,flip_side hxu,hz,hzu.symm⟩
  have hpass' := next_turn hB (flip_side hx) hxu hu hC hz hzu hzb
  apply crossing_tri hs hf''
  intro hh
  have hh' : (B,x,u) ∈ predecessors S (entering S (nontriangles S)) :=
    mem_filter.mpr ⟨hf',_,hh,hpass'⟩
  exact hn (mem_union_right _ (mem_union_right _
    (mem_filter.mpr ⟨hf,_,hh',hpass⟩)))

theorem gate_of_open (hs : Spans S) (hf : (A,p,x) ∈ flags S) (ha : Good S A)
    (hb : Good S (flip A p)) (hn : (A,p,x) ∉ blocked S) :
    Gate S A p (line p x) := by
  obtain ⟨ht,hp,hx,hpx⟩ := mem_flags.mp hf
  have hg := ha
  refine ⟨ha,hb,?_,?_,passing_outer hs hf hn⟩
  · intro a ha hap hal
    rw [ht.same hs hp hx hpx ha hap hal]
    exact crossing_tri hs hf fun h => hn (mem_union_left _ (mem_union_left _ h))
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
      (mem_filter.mpr ⟨hf,t,hr,h⟩)))

end Orchard.Dual

#print axioms Orchard.Dual.passing_outer
#print axioms Orchard.Dual.gate_of_open
