import Orchard.SwitchingRows
import Orchard.SweepRun

/-!
# A switching interval in an ordered real sweep

A block [a,b) uses the central gap tests at indices a through b-2.
The turn at the right endpoint is needed only up to b-3. The common
side tests involve only successive interior gaps, leaving both end
gaps free of outer tests.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual.Sweep
open RealRows (Run)

variable {S : Finset Point} {p : Point} (w : Sweep S p) {a b : ℕ}

theorem run_switch (hs : Spans S) (hab : a+5 ≤ b) (hb : b ≤ w.m)
    (hg : ∀ j, a ≤ j → j+1 < b → Good S (w.A j) ∧ Good S (flip (w.A j) p))
    (ht : ∀ j, a ≤ j → j+2 < b → RightTri S (w.A j) p (w.L (j+1)) ∧
      RightTri S (flip (w.A j) p) p (w.L (j+1)))
    (hc : ∀ j, a ≤ j → j+4 < b → CommonSide S (w.A (j+1)) (w.A (j+2)) p) :
    ∃ v : Run, v.Valid S p ∧ ∀ i, a ≤ i → i < b → w.block i ⊆ v.partners := by
  have hh (j : ℕ) (hj : a ≤ j) (hj' : j+1 < b) : Patch S (w.A j) 0 := (hg j hj hj').1
  have hname (j : ℕ) : ∃ q r, j < b-a → w.Named a b (a+j) q r := by
    by_cases hj : j < b-a
    · obtain ⟨q,r,h⟩ := w.name (by omega) hb hh (Nat.le_add_right _ _) (by omega : a+j < b)
      exact ⟨q,r,fun _ => h⟩
    · exact ⟨p,p,fun h => (hj h).elim⟩
  choose q r h using hname
  have hd (i j : ℕ) (hi : i < b-a) (hj : j < b-a) (hne : i ≠ j) :
      Orchard.line p (q i) ≠ Orchard.line p (q j) := by
    rw [(h i hi).2.1,(h j hj).2.1]
    exact w.distinct _ _ (by omega) (by omega) (by omega)
  have hrow : Row S (b-a) p q r (fun j => w.A (a+j)) 0 := by
    refine ⟨fun j hj => (h j hj).1,?_,fun j hj => hh _ (by omega) (by omega),?_⟩
    · intro j hj
      have h₁ := h j (by omega)
      have h₂ := h (j+1) hj
      have h₃ := h₂.2.2.1 (by omega)
      rw [show a+(j+1)-1 = a+j by omega] at h₃
      refine ⟨(hh (a+j) (by omega) (by omega)).tri,(w.wall (a+j) (by omega)).2,
        h₁.2.2.2 (by omega),h₃,h₁.1.pr,h₂.1.pq,?_⟩
      intro he
      apply hd j (j+1) (by omega) hj (by omega)
      rw [← he]
      exact line_unique ⟨p,q j,h₁.1.pq,rfl⟩ (left_mem_line _ _) h₁.1.col h₁.1.pr
    · intro j hj
      have h₂ := h (j+1) (by omega)
      rw [← Nat.add_assoc]
      exact w.flip_pair (by omega) h₂.1 (by rw [h₂.2.1,Nat.add_assoc])
  have hvalid : ∃ u v, (Run.mk (b-a) q r u v).Valid S p := by
    apply hrow.valid_switch hs (by omega) hd
    · exact fun j hj => (hg (a+j) (by omega) (by omega)).2
    · intro j hj
      rw [(h (j+1) (by omega)).2.1,← Nat.add_assoc]
      exact ht (a+j) (by omega) (by omega)
    · intro j hj
      simp only [← Nat.add_assoc]
      exact hc (a+j) (by omega) (by omega)
  obtain ⟨u,v,hv⟩ := hvalid
  refine ⟨_,hv,?_⟩
  intro i ha hi t ht
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ha
  have hj : j < b-a := by omega
  have h₁ := h j hj
  unfold block at ht
  split at ht
  · obtain ⟨htp,ht⟩ := mem_erase.mp ht
    obtain ⟨ht,hl⟩ := mem_pointsOn.mp ht
    rw [← h₁.2.1] at hl
    rcases ((h₁.1.mem_iff ht).mp hl).resolve_left htp with he|he
    · subst t; exact Run.q_mem hj
    · subst t; exact Run.r_mem hj
  · exact (notMem_empty _ ht).elim

end Orchard.Dual.Sweep

#print axioms Orchard.Dual.Sweep.run_switch
