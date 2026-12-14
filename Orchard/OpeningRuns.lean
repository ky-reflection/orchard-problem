import Orchard.TerminalTest

/-!
# An allowance with no opening term

A damaged central chamber pays both orders in both opening sectors.
If all centers are good, a failed first turn pays one order in each
opening sector and removes the last test in two sweeps. In either case
the four sweeps and the antipodal factor pay for the initial interval.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Run System ArrangementRuns)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S A : Finset Point} {p x : Point} {l : Set Point}

theorem Sweep.failed_neighbor (w : Sweep S p) {i : ℕ} (hi : i+1 < w.m)
    (h : Crossed S A (w.A i) p l ∨ Crossed S A (w.mirror.A i) p l)
    (ha : A ∈ positiveSides S p) (hg : Good S A) (hx : x ∈ sides S A) (hxp : x ≠ p)
    (hxl : x ∈ l) (hl : l ∈ lines S ∧ p ∈ l) (hn : ¬ Tri S (flip A x)) :
    FailedTurn S (w.A i) p l := by
  rcases h with h|h
  · have hb : w.A i ∈ positiveSides S p :=
      mem_filter.mpr ⟨mem_filter.mpr (w.wall _ hi),w.fixed _ hi⟩
    exact Or.inl (h.right_failure ha hb hg hx hxp hxl hl.1 hl.2 hn)
  · have hb : w.mirror.A i ∈ positiveSides S p :=
      mem_filter.mpr ⟨mem_filter.mpr (w.mirror.wall _ hi),w.mirror.fixed _ hi⟩
    exact Or.inr (h.right_failure ha hb hg hx hxp hxl hl.1 hl.2 hn)

theorem PencilChart.opening_saved (d : PencilChart S p) (hs : Spans S)
    (ha : A ∈ positiveSides S p) (ho : d.EndSigns A) (hg : Good S A)
    (hx : x ∈ sides S A) (hxp : x ≠ p) (hn : ¬ Tri S (flip A x)) :
    d.sweep.endCost + d.sweep.reverse.endCost +
      (d.sweep.mirror.endCost + d.sweep.mirror.reverse.endCost) + 4 ≤
      ∑ B ∈ positiveSides S p, directionLoad RefinedGate S B p := by
  have hm : 2 ≤ d.m := d.sweep.two hs d.hp
  have ht := d.four_open RefinedGate hs ha ho
  have hp := opening_price ha hg hx hxp hn
  obtain ⟨hl,hr⟩ := ho.neighbors hm
  rcases ho.endpoint hm ha hg hx hxp with hl'|hr'
  · have hf := d.sweep.failed_neighbor (i := 0) hm hl ha hg hx hxp hl'
      (d.determined (by omega)) hn
    have := d.sweep.first_save hm hf
    have := d.sweep.endCost_le
    have := d.sweep.mirror.endCost_le
    omega
  · have hf := d.sweep.failed_neighbor (i := d.m-2) (show d.m-2+1 < d.m by omega)
      hr ha hg hx hxp hr' (d.determined (by omega)) hn
    have := d.sweep.last_save hm hf
    have := d.sweep.reverse.endCost_le
    have := d.sweep.mirror.reverse.endCost_le
    omega

theorem best_end (hs : Spans S) (hp : p ∈ S) (hc : ¬ BrokenCenter S p) :
    ∃ w : Sweep S p, 8*(w.endCost+1) ≤ refinedLoadAt S p := by
  obtain ⟨A,ha,x,hx,hxp,hn⟩ := turn_obstruction hs hp hc
  obtain ⟨hm,hp⟩ := mem_filter.mp (mem_filter.mp ha).1
  have hg : Good S A := by_contra fun h => hc ⟨A,hm,hp,h⟩
  obtain ⟨d,ho⟩ := PencilChart.open_at hm hp
  have ht := d.opening_saved hs ha ho hg hx hxp hn
  have hu : 2 * (∑ B ∈ positiveSides S p, directionLoad RefinedGate S B p) ≤ refinedLoadAt S p :=
    positive_directions refined_symmetric S p
  by_contra hh
  have hf (w : Sweep S p) : ¬ 8*(w.endCost+1) ≤ refinedLoadAt S p :=
    fun h => hh ⟨w,h⟩
  have := hf d.sweep
  have := hf d.sweep.reverse
  have := hf d.sweep.mirror
  have := hf d.sweep.mirror.reverse
  omega

theorem opening_runs (hs : Spans S) (hp : p ∈ S) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card + 8*massAt S p ≤
        refinedLoadAt S p + defectDegree S p := by
  by_cases hc : BrokenCenter S p
  · exact broken_runs refined_symmetric hs hc (fun _ _ _ h => h.1)
      (fun _ _ w _ _ => w.run_refined hs) hp
  obtain ⟨w,hw⟩ := best_end hs hp hc
  obtain ⟨L,hL,hl⟩ := w.end_runs hs hp hc
  exact ⟨L,hL,by omega⟩

theorem assemble_opening {b : Point → ℕ}
    (hr : ∀ p ∈ S, ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card + 8*massAt S p ≤
        b p + defectDegree S p) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge ≤
      (∑ p ∈ S, (b p : ℤ)) + 2 * (defects S : ℤ) - 8 * (mass S : ℤ) := by
  have hw (p : Point) : ∃ L : List Run, p ∈ S →
      (∀ d ∈ L, d.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card + 8*massAt S p ≤
        b p + defectDegree S p := by
    by_cases hp : p ∈ S
    · obtain ⟨L,hL⟩ := hr p hp
      exact ⟨L,fun _ => hL⟩
    · exact ⟨[],fun h => (hp h).elim⟩
  let c : ArrangementRuns S :=
    ⟨fun p => Classical.choose (hw p),fun p hp => (Classical.choose_spec (hw p) hp).1⟩
  refine ⟨c,?_⟩
  rw [System.total_charge]
  have hc : ∑ p ∈ S, (c.system.pivot p).charge ≤
      ∑ p ∈ S, ((b p : ℤ) + (defectDegree S p : ℤ) - 8 * (massAt S p : ℤ)) := by
    apply sum_le_sum
    intro p hp
    rw [ArrangementRuns.charge]
    have := (Classical.choose_spec (hw p) hp).2
    dsimp only [c]
    omega
  have hd : (∑ p ∈ S, (defectDegree S p : ℤ)) = 2 * (defects S : ℤ) := by
    rw [← Nat.cast_sum,sum_defectDegree,Nat.cast_mul,Nat.cast_ofNat]
  have hm : (∑ p ∈ S, (massAt S p : ℤ)) = (mass S : ℤ) := by
    rw [← Nat.cast_sum,sum_massAt]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,hd,hm] at hc
  exact hc

theorem opening_credit (hs : Spans S) :
    ∃ c : ArrangementRuns S, total c.system.pivots Pivot.charge ≤
      (∑ p ∈ S, (refinedLoadAt S p : ℤ)) + 2 * (defects S : ℤ) - 8 * (mass S : ℤ) :=
  assemble_opening (b := refinedLoadAt S) fun _ => opening_runs hs

end Orchard.Dual

#print axioms Orchard.Dual.PencilChart.opening_saved
#print axioms Orchard.Dual.best_end
#print axioms Orchard.Dual.opening_runs
#print axioms Orchard.Dual.assemble_opening
#print axioms Orchard.Dual.opening_credit
