import Orchard.SweepNames
import Orchard.DualLayers
import Orchard.RunPartition
import Mathlib.Tactic.Choose

/-!
# Retaining runs in a real sweep

Cut a line at failed gaps. Long intervals give an ordered run. A short
interval has at most four columns and therefore costs at most eight
partners. Nontriple directions are paid through the defect degree.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual.Sweep
open RealRows (Run System partition_runs gapCost)

variable {S : Finset Point} {p : Point} (w : Sweep S p) {a b i : ℕ}

def block (i : ℕ) : Finset Point :=
  if w.L i ∈ tripleLines S then (pointsOn S (w.L i)).erase p else ∅

theorem small_block (hp : p ∈ S) (i : ℕ) (hi : i < w.m) : (w.block i).card ≤ 2 := by
  unfold block
  split
  · next h =>
      rw [card_erase_of_mem (mem_pointsOn.mpr ⟨hp,(w.line i hi).2⟩),(mem_tripleLines.mp h).2]
  · simp

theorem all_blocks (q : Point) (hq : q ∈ S.erase p) (ht : Orchard.line p q ∈ tripleLines S) :
    ∃ i, i < w.m ∧ q ∈ w.block i := by
  obtain ⟨i,hi,he⟩ := w.cover q hq
  refine ⟨i,hi,?_⟩
  rw [block,← he,ite_eq_left ht]
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  exact mem_erase.mpr ⟨hne,mem_pointsOn.mpr ⟨hq,right_mem_line _ _⟩⟩

theorem run (hs : Spans S) (hab : a+5 ≤ b) (hb : b ≤ w.m)
    (hh : ∀ j, a ≤ j → j+1 < b → Patch S (w.A j) 3) :
    ∃ v : Run, v.Valid S p ∧ ∀ i, a ≤ i → i < b → w.block i ⊆ v.partners := by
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
  have hrow : Row S (b-a) p q r (fun j => w.A (a+j)) 3 := by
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
  obtain ⟨u,v,hv⟩ := hrow.valid hs (by omega) hd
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

theorem gap_bound (d : ℕ) :
    gapCost w.m (fun i => Patch S (w.A i) d) ≤ errors S d p := by
  unfold gapCost errors
  apply card_le_card_of_injOn w.A
  · intro i hi
    obtain ⟨hm,hn⟩ := mem_filter.mp hi
    have h := mem_range.mp hm
    have hw := w.wall i (by omega)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw.1,hn⟩,hw.2⟩
  · intro i hi j hj he
    have := mem_range.mp (mem_filter.mp hi).1
    have := mem_range.mp (mem_filter.mp hj).1
    exact w.inj i j (by omega) (by omega) he

include w in
theorem strips (hs : Spans S) (hp : p ∈ S) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card ≤
        8*(errors S 3 p+1)+defectDegree S p := by
  obtain ⟨L,hL,hcost⟩ := partition_runs (E := fun i => Patch S (w.A i) 3)
    hp (w.small_block hp) w.all_blocks fun _ _ => w.run hs
  have := w.gap_bound 3
  exact ⟨L,hL,by omega⟩

end Orchard.Dual.Sweep

#print axioms Orchard.Dual.Sweep.run
#print axioms Orchard.Dual.Sweep.gap_bound
#print axioms Orchard.Dual.Sweep.strips
