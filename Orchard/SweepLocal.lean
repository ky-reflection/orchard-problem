import Orchard.SweepGate
import Orchard.SweepRun

/-!
# Retaining runs with directional gap tests

The two first rows are propagated by turning at one endpoint of each
central edge. The chosen side also propagates a second row. No tests
at unspecified chambers of a radius-three neighbourhood are needed.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular Run System partition_runs gapCost)

variable {S : Finset Point} {p : Point} {m : ℕ} {q r : ℕ → Point} {A : ℕ → Finset Point}

namespace Row

theorem valid_gate (h : Row S m p q r A 0) (hs : Spans S) (hm : 5 ≤ m)
    (hd : ∀ i j, i < m → j < m → i ≠ j → line p (q i) ≠ line p (q j))
    (hg : ∀ i, i+1 < m → Gate S (A i) p (line p (q (i+1)))) :
    ∃ u v, (Run.mk m q r u v).Valid S p := by
  have hR := h.reverse_at hs (fun i hi => (hg i hi).2.1)
  have ht (i : ℕ) (hi : i+2 < m) : Tri S (between A q i) := by
    have f := h.face i (by omega)
    exact (hg i (by omega)).2.2.1 _ f.third f.pr.symm (right_mem_line _ _)
  obtain ⟨u,hu⟩ := h.fixed_at hs (by omega) ht
  obtain ⟨v,hv⟩ := hR.fixed_at hs (by omega) (by
    intro i hi
    have f := hR.face i (by omega)
    exact (hg i (by omega)).2.2.2.1 _ f.third f.pr.symm (h.central (i+1) (by omega)).col)
  let C := fun i => flip (between A q i) u
  have hC (i : ℕ) (hi : i+2 < m) :
      Good S (C i) ∧ ∀ z ∈ sides S (C i), z ≠ u → z ≠ r i → Tri S (flip (C i) z) := by
    have f := h.face i (by omega)
    exact (hg i (by omega)).2.2.2.2 _ f.third f.pr.symm (right_mem_line _ _)
      _ f.second f.pq.symm f.qr _ (hu i (by omega)).swap.swap_last
  have hN := h.next_at hs hu ht (fun i hi => (hC i hi).1)
  obtain ⟨w,hw⟩ := hN.fixed_at hs (by omega) (by
    intro i hi
    have f := hN.face i (by omega)
    exact (hC i (by omega)).2 _ f.third f.pr.symm f.qr.symm)
  refine ⟨u,v,hm,h.central,hd,hu,hv,?_⟩
  intro i hi
  change i+4 < m at hi
  exact Or.inl ⟨w,hw i (by omega),hw (i+1) (by omega),hw (i+2) (by omega)⟩

end Row

namespace Sweep

variable (w : Sweep S p) {a b : ℕ}

theorem run_gate (hs : Spans S) (hab : a+5 ≤ b) (hb : b ≤ w.m)
    (hg : ∀ j, a ≤ j → j+1 < b → Gate S (w.A j) p (w.L (j+1))) :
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
  obtain ⟨u,v,hv⟩ := hrow.valid_gate hs (by omega) hd (by
    intro i hi
    rw [(h (i+1) hi).2.1,← Nat.add_assoc]
    exact hg (a+i) (by omega) (by omega))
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

theorem strips_gate (hs : Spans S) (hp : p ∈ S) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card ≤
        8*(gapCost w.m (fun i => Gate S (w.A i) p (w.L (i+1)))+1)+defectDegree S p :=
  partition_runs hp (w.small_block hp) w.all_blocks fun _ _ => w.run_gate hs

end Sweep
end Orchard.Dual

#print axioms Orchard.Dual.Row.valid_gate
#print axioms Orchard.Dual.Sweep.run_gate
#print axioms Orchard.Dual.Sweep.strips_gate
