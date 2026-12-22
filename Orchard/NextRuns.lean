import Orchard.NextGate
import Orchard.OpeningRuns

/-!
# Opening the sweep with the test on the next central pair

When a central pair is damaged, open there and test a turn only if
the next central pair is good. When all central pairs are good the
new test is equivalent to the original one. The same endpoint credit
then applies to the last turn, including both choices of bank.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Regular Run System ArrangementRuns)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S A : Finset Point} {p x r : Point} {l : Set Point}

theorem Tri.across_pair (ht : Tri S A) (hp : p ∈ sides S A) (hx : x ∈ sides S A)
    (hr : Regular S p x r) :
    flip (flip A x) r ∈ chambers S ∧ p ∈ sides S (flip (flip A x) r) := by
  obtain ⟨v,hw,he⟩ : ∃ v, Weak S A v ∧ ∀ t : Point, val t v = 0 ↔ t ∈ line p x := by
    rcases ht.vertex hp hx hr.pq with h|h
    · exact ⟨_,h,fun _ => cross_zero⟩
    · exact ⟨_,h,fun _ => by simp only [val_opposite,neg_eq_zero,cross_zero]⟩
  have hvx := (he x).mpr (right_mem_line _ _)
  have hvr := (he r).mpr hr.col
  have hs := ht.rotate hx hp hr.swap
  have hc := flip_chamber hs
  obtain ⟨a,ha,hne,ha'⟩ := second_side hc ((hw.flip hvx).flip hvr) hvr hvx hr.qr hr.q_mem
  refine ⟨hc,?_⟩
  rcases (hr.mem_iff (sides_subset _ _ ha)).mp ((he a).mp ha') with rfl|rfl|rfl
  · exact ha
  · exact (not_both (flip_chamber hx) hs (flip_side hx) hr.swap_last.swap.swap_last ha).elim
  · exact (hne rfl).elim

theorem ready_intact (hc : ¬ BrokenCenter S p) (ha : A ∈ chambers S) (hp : p ∈ sides S A)
    (l : Set Point) : Ready S A p l := by
  have hg : Good S A := by_contra fun h => hc ⟨A,ha,hp,h⟩
  intro x hx _ _ r hr
  obtain ⟨hb,hm⟩ := hg.1.across_pair hp hx hr
  exact ⟨by_contra fun h => hc ⟨_,hb,hm,h⟩,
    by_contra fun h => hc ⟨_,flip_chamber hm,flip_side hm,h⟩⟩

theorem intact_gate (hc : ¬ BrokenCenter S p) (ha : A ∈ chambers S) (hp : p ∈ sides S A)
    (l : Set Point) : NextGate S A p l ↔ RefinedGate S A p l :=
  ⟨fun h => h.2.2 (ready_intact hc ha hp l),fun h => ⟨h.1,h.2.1,fun _ => h⟩⟩

theorem next_intact (hc : ¬ BrokenCenter S p) : nextLoadAt S p = refinedLoadAt S p := by
  unfold nextLoadAt directionPrice refinedLoadAt
  apply sum_congr rfl
  intro A hA
  obtain ⟨ha,hp⟩ := mem_filter.mp hA
  simp only [directionLoad,refinedGateLoad,intact_gate hc ha hp]

namespace Sweep

variable (w : Sweep S p)

theorem next_ready {i : ℕ} (hi : i+2 < w.m)
    (hg : Good S (w.A (i+1)) ∧ Good S (flip (w.A (i+1)) p)) :
    Ready S (w.A i) p (w.L (i+1)) := by
  intro x _ hxp hxl r hr
  have hl := w.line (i+1) (by omega)
  have he := line_unique (mem_lines.mp hl.1).1 hl.2 hxl hxp.symm
  dsimp only
  rw [← w.flip_pair hi hr he.symm]
  exact hg

theorem run_next (hs : Spans S) {a b : ℕ} (hab : a+5 ≤ b) (hb : b ≤ w.m)
    (hg : ∀ i, a ≤ i → i+1 < b → NextGate S (w.A i) p (w.L (i+1))) :
    ∃ v : Run, v.Valid S p ∧ ∀ i, a ≤ i → i < b → w.block i ⊆ v.partners := by
  have hh (i : ℕ) (ha : a ≤ i) (hi : i+1 < b) : Good S (w.A i) ∧ Good S (flip (w.A i) p) :=
    ⟨(hg i ha hi).1,(hg i ha hi).2.1⟩
  apply w.run_end hs hab hb hh
  intro i ha hi
  exact (hg i ha (by omega)).2.2 (w.next_ready (by omega) (hh (i+1) (by omega) hi))

end Sweep

theorem next_runs (hs : Spans S) (hp : p ∈ S) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card + 8*massAt S p ≤
        nextLoadAt S p + defectDegree S p := by
  by_cases hc : BrokenCenter S p
  · exact broken_runs next_symmetric hs hc (fun _ _ _ h => h.1)
      (fun _ _ w _ _ => w.run_next hs) hp
  rw [next_intact hc]
  exact opening_runs hs hp

theorem next_credit (hs : Spans S) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge ≤
      (∑ p ∈ S, (nextLoadAt S p : ℤ)) + 2 * (defects S : ℤ) - 8 * (mass S : ℤ) :=
  assemble_opening (b := nextLoadAt S) fun _ => next_runs hs

end Orchard.Dual

#print axioms Orchard.Dual.Tri.across_pair
#print axioms Orchard.Dual.next_intact
#print axioms Orchard.Dual.Sweep.run_next
#print axioms Orchard.Dual.next_runs
#print axioms Orchard.Dual.next_credit
