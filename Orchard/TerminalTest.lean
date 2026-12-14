import Orchard.OpenNeighbors

/-!
# Omitting the final right turn

On a pivot with no broken central sectors, the terminal gap is always
admissible because there is no next central triangle to reach. A
failed turn bordering the opening therefore saves one cut on each
bank of one of the two traversal orders.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Run System gapCost partition_credit)

variable {S A : Finset Point} {p x : Point} {l : Set Point}

/-- A failure of the first turn on either bank affects both tests. -/
def FailedTurn (S A : Finset Point) (p : Point) (l : Set Point) : Prop :=
  ¬ RightTri S A p l ∨ ¬ RightTri S (flip (S \ A) p) p l

theorem FailedTurn.both (h : FailedTurn S A p l) (ha : A ∈ chambers S) (hp : p ∈ S) :
    ¬ RefinedGate S A p l ∧ ¬ RefinedGate S (flip (S \ A) p) p l := by
  rcases h with h | h
  · refine ⟨fun ht => h ht.2.2.1,fun ht => h ?_⟩
    have hn := ht.2.2.2.1
    rw [flip_flip] at hn
    have := hn.antipode (antipode_chamber ha)
    rwa [double_antipode ha] at this
  · refine ⟨fun ht => h ?_,fun ht => h ht.2.2.1⟩
    rw [antipode_flip A hp]
    exact ht.2.2.2.1.antipode ht.2.1.1.1

theorem positive_price (hx : x ∈ sides S A) (hxp : x ≠ p)
    (h : ¬ RefinedGate S A p (line p x)) : 1 ≤ directionLoad RefinedGate S A p := by
  unfold directionLoad
  split
  · exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_erase.mpr ⟨hxp,hx⟩,h⟩⟩
  · decide

theorem opening_price (ha : A ∈ positiveSides S p) (hg : Good S A)
    (hx : x ∈ sides S A) (hxp : x ≠ p) (hn : ¬ Tri S (flip A x)) :
    2 ≤ directionLoad RefinedGate S A p + directionLoad RefinedGate S (flip (S \ A) p) p := by
  have hp := (mem_filter.mp (mem_filter.mp ha).1).2
  have hs := sides_subset _ _ hp
  obtain ⟨r,hr⟩ := RealRows.Regular.third hs (sides_subset _ _ hx) hxp.symm
    (hg.2 _ hp _ hx hxp.symm)
  have hf : FailedTurn S A p (line p x) := Or.inl fun h => hn (h x hx hxp (right_mem_line _ _))
  obtain ⟨h₁,h₂⟩ := hf.both hg.1.1 hs
  have hr' : r ∈ sides S (flip (S \ A) p) := by
    rw [antipode_flip A hs,antipode_sides (flip_chamber hp)]
    exact hg.1.rotate hp hx hr
  have he := line_unique (l := line p x) ⟨p,x,hxp.symm,rfl⟩ (left_mem_line _ _)
    (show r ∈ line p x from hr.col) hr.pr
  rw [he] at h₂
  exact Nat.add_le_add (positive_price hx hxp h₁) (positive_price hr' hr.pr.symm h₂)

namespace Sweep

variable (w : Sweep S p)

def EndOK (i : ℕ) : Prop :=
  i+2 < w.m → RefinedGate S (w.A i) p (w.L (i+1))

def endCost : ℕ := gapCost w.m w.EndOK

theorem endCost_le : w.endCost ≤ w.rejections RefinedGate := by
  unfold endCost rejections gapCost
  apply card_le_card
  intro i hi
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,fun he => hn (fun _ => he)⟩

theorem endCost_lt (hm : 2 ≤ w.m)
    (he : ¬ RefinedGate S (w.A (w.m-2)) p (w.L (w.m-1))) :
    w.endCost < w.rejections RefinedGate := by
  unfold endCost rejections gapCost
  apply card_lt_card
  constructor
  · intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,fun h => hn (fun _ => h)⟩
  · intro h
    have hu := h (mem_filter.mpr ⟨mem_range.mpr (by omega : w.m-2 < w.m-1),by
      dsimp only
      rw [show w.m-2+1 = w.m-1 by omega]
      exact he⟩)
    exact (mem_filter.mp hu).2 (fun h => by omega)

theorem last_save (hm : 2 ≤ w.m)
    (he : FailedTurn S (w.A (w.m-2)) p (w.L (w.m-1))) :
    w.endCost + w.mirror.endCost + 2 ≤
      w.rejections RefinedGate + w.mirror.rejections RefinedGate := by
  obtain ⟨ha,hp⟩ := w.wall (w.m-2) (by omega)
  obtain ⟨h₁,h₂⟩ := he.both ha (sides_subset _ _ hp)
  have := w.endCost_lt hm h₁
  have := w.mirror.endCost_lt hm h₂
  omega

theorem first_save (hm : 2 ≤ w.m) (he : FailedTurn S (w.A 0) p (w.L 0)) :
    w.reverse.endCost + w.mirror.reverse.endCost + 2 ≤
      w.reverse.rejections RefinedGate + w.mirror.reverse.rejections RefinedGate := by
  obtain ⟨ha,hp⟩ := w.wall 0 hm
  obtain ⟨h₁,h₂⟩ := he.both ha (sides_subset _ _ hp)
  have h₃ := w.reverse.endCost_lt hm (by
    change ¬ RefinedGate S (w.A (w.m-2-(w.m-2))) p (w.L (w.m-1-(w.m-1)))
    rw [Nat.sub_self,Nat.sub_self]
    exact h₁)
  have h₄ := w.mirror.reverse.endCost_lt hm (by
    change ¬ RefinedGate S (w.mirror.A (w.m-2-(w.m-2))) p (w.L (w.m-1-(w.m-1)))
    rw [Nat.sub_self,Nat.sub_self]
    exact h₂)
  omega

theorem end_runs (hs : Spans S) (hp : p ∈ S) (hc : ¬ BrokenCenter S p) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card + 8*massAt S p ≤
        8*(w.endCost + 1) + defectDegree S p := by
  have hg (i : ℕ) (hi : i+1 < w.m) : Good S (w.A i) ∧ Good S (flip (w.A i) p) := by
    obtain ⟨ha,hm⟩ := w.wall i hi
    exact ⟨by_contra fun h => hc ⟨_,ha,hm,h⟩,
      by_contra fun h => hc ⟨_,flip_chamber hm,flip_side hm,h⟩⟩
  have hf := w.isolated_fits (E := w.EndOK) hp fun i hi _ => (hg i hi).1
  obtain ⟨L,hL,hl⟩ := partition_credit hp hf w.all_blocks (by
    intro a b hab hb h
    exact w.run_end hs hab hb (fun i _ hi => hg i (by omega))
      (fun i ha hi => h i ha (by omega) (by omega)))
  rw [w.isolated_sum hp] at hl
  exact ⟨L,hL,hl⟩

end Sweep
end Orchard.Dual

#print axioms Orchard.Dual.opening_price
#print axioms Orchard.Dual.Sweep.first_save
#print axioms Orchard.Dual.Sweep.last_save
#print axioms Orchard.Dual.Sweep.end_runs
