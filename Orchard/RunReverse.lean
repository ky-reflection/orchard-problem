import Orchard.CrossInterior

/-!
# Retaining the same strip in either order

Reversing the order exchanges the two shifted rows and reverses each
of the three tests in a five-column window. The partners and the set
of row points are preserved.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows

namespace Run

def rev (d : Run) : Run := ⟨d.m,fun i => d.q (d.m-1-i),fun i => d.r (d.m-1-i),d.v,d.u⟩

variable {S : Finset Point} {p : Point} {d : Run} {i m : ℕ}

private theorem rev_outer {q r : ℕ → Point} (hi : i+4 < m)
    (h : Outer S q r (m-5-i)) :
    Outer S (fun i => r (m-1-i)) (fun i => q (m-1-i)) i := by
  obtain ⟨w,a,b,c⟩ := h
  refine ⟨w,?_,?_,?_⟩ <;> dsimp only
  · rw [show m-1-(i+2) = m-5-i+2 by omega,show m-1-i = m-5-i+4 by omega]
    exact c.swap_last
  · rw [show m-1-(i+3) = m-5-i+1 by omega,show m-1-(i+1) = m-5-i+3 by omega]
    exact b.swap_last
  rw [show m-1-(i+4) = m-5-i by omega,show m-1-(i+2) = m-5-i+2 by omega]
  exact a.swap_last

theorem Valid.rev (h : d.Valid S p) : d.rev.Valid S p where
  five := h.five
  central i hi := h.central (d.m-1-i) (by have := h.five; omega)
  distinct i j hi hj hn := by
    change i < d.m at hi
    change j < d.m at hj
    exact h.distinct (d.m-1-i) (d.m-1-j) (by omega) (by omega) (by omega)
  plus i hi := by
    change i+1 < d.m at hi
    have k := (h.minus (d.m-1-(i+1)) (by omega)).swap_last
    rw [show d.m-1-(i+1)+1 = d.m-1-i by omega] at k
    exact k
  minus i hi := by
    change i+1 < d.m at hi
    have k := (h.plus (d.m-1-(i+1)) (by omega)).swap_last
    rw [show d.m-1-(i+1)+1 = d.m-1-i by omega] at k
    exact k
  outer i hi := by
    change i+4 < d.m at hi
    exact (h.outer (d.m-5-i) (by omega)).symm.imp (rev_outer hi) (rev_outer hi)

theorem Traced.rev (h : d.Traced S p) : d.rev.Traced S p := by
  intro i hi
  change i+1 < d.m at hi
  have k := (h (d.m-1-(i+1)) (by omega)).symm
  rw [show d.m-1-(i+1)+1 = d.m-1-i by omega] at k
  exact k

private theorem rev_image (q : ℕ → Point) :
    (range m).image (fun i => q (m-1-i)) = (range m).image q := by
  ext x
  simp only [mem_image,mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,by omega,rfl⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨m-1-i,by omega,by rw [show m-1-(m-1-i) = i by omega]⟩

@[simp] theorem partners_rev (d : Run) : d.rev.partners = d.partners := by
  simp only [partners,rev,rev_image]

@[simp] theorem region_rev (d : Run) (p : Point) : d.rev.region p = d.region p := by
  rw [region,partners_rev,region]
  simp only [rows,rev,pair_comm d.v d.u]

end Run

variable {S : Finset Point} {p q : Point} {d : Run} {i : ℕ}

theorem Interior.rev (h : Interior S p q d i) : Interior S p q d.rev (d.m-3-i) := by
  have hi := h.bound
  refine ⟨h.valid.rev,h.traced.rev,by change d.m-3-i+2 < d.m; omega,?_⟩
  simpa only [Run.rev,show d.m-1-(d.m-3-i+1) = i+1 by omega] using h.partner

end Orchard.RealRows

#print axioms Orchard.RealRows.Interior.rev
#print axioms Orchard.RealRows.Run.region_rev
