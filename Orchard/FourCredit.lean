import Orchard.ShortCredit

/-!
# Averaging the actual short-interval savings over all four sweeps

The opening is chosen before measuring any short intervals. The four
orders are evaluated on that same opening. The cheapest resulting
run list costs at most their average, so the total allowance includes
all four short-interval credits with factor one quarter.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (Run System ArrangementRuns gapCost)
open OrchardLosses (total)
open OrchardTail (Pivot)

variable {S : Finset Point} {p : Point}

namespace Sweep

variable (w : Sweep S p)

def openTest (i : ℕ) : Prop :=
  if BrokenCenter S p then RefinedGate S (w.A i) p (w.L (i+1)) else w.EndOK i

def openCuts := gapCost w.m w.openTest

def OpenCost : Prop :=
  2 * (w.openCuts + w.reverse.openCuts +
    (w.mirror.openCuts + w.mirror.reverse.openCuts) + 4) ≤ refinedLoadAt S p

def rebate : ℕ := w.shortTotal w.openTest

def fourShort : ℕ :=
  w.rebate + w.reverse.rebate + (w.mirror.rebate + w.mirror.reverse.rebate)

theorem openCuts_broken (hc : BrokenCenter S p) : w.openCuts = w.rejections RefinedGate := by
  unfold openCuts rejections
  exact congrArg (gapCost w.m) (funext fun _ => ite_eq_left hc)

theorem openCuts_intact (hc : ¬ BrokenCenter S p) : w.openCuts = w.endCost := by
  unfold openCuts endCost
  exact congrArg (gapCost w.m) (funext fun _ => ite_eq_right hc)

theorem open_rebate (hs : Spans S) (hp : p ∈ S) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card + 8*massAt S p +
        w.rebate ≤ 8*(w.openCuts+1)+defectDegree S p := by
  have hg (i : ℕ) (hi : i+1 < w.m) (h : w.openTest i) :
      Good S (w.A i) ∧ Good S (flip (w.A i) p) := by
    unfold openTest at h
    split at h
    · exact ⟨h.1,h.2.1⟩
    · next hc =>
        obtain ⟨ha,hm⟩ := w.wall i hi
        exact ⟨by_contra fun h => hc ⟨_,ha,hm,h⟩,
          by_contra fun h => hc ⟨_,flip_chamber hm,flip_side hm,h⟩⟩
  apply w.short_runs w.openTest hp (fun i hi h => (hg i hi h).1)
  intro a b hab hb h
  apply w.run_end hs hab hb (fun i ha hi => hg i (by omega) (h i ha hi))
  intro i ha hi
  have he := h i ha (by omega)
  unfold openTest at he
  split at he
  · exact he
  · exact he (by omega)

theorem average_rebate (hs : Spans S) (hp : p ∈ S) (ho : w.OpenCost) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      4 * (8*L.length + (S.erase p \ System.union (L.map Run.partners)).card + 8*massAt S p) +
        w.fourShort ≤ 4 * (refinedLoadAt S p + defectDegree S p) := by
  by_contra hn
  have hh (v : Sweep S p) :
      4 * (refinedLoadAt S p + defectDegree S p + v.rebate) <
      4 * (8*(v.openCuts+1)+defectDegree S p) + w.fourShort := by
    obtain ⟨L,hL,hl⟩ := v.open_rebate hs hp
    have he : ¬ 4 * (8*L.length + (S.erase p \ System.union (L.map Run.partners)).card +
        8*massAt S p) + w.fourShort ≤ 4 * (refinedLoadAt S p + defectDegree S p) :=
      fun h => hn ⟨L,hL,h⟩
    omega
  have := hh w
  have := hh w.reverse
  have := hh w.mirror
  have := hh w.mirror.reverse
  unfold OpenCost at ho
  unfold fourShort at *
  omega

end Sweep

theorem open_cost_exists (hs : Spans S) (hp : p ∈ S) :
    ∃ w : Sweep S p, w.OpenCost := by
  have hu : 2 * (∑ B ∈ positiveSides S p, directionLoad RefinedGate S B p) ≤ refinedLoadAt S p :=
    positive_directions refined_symmetric S p
  by_cases hc : BrokenCenter S p
  · obtain ⟨A,ha,hn⟩ := hc.positive
    obtain ⟨hm,hp⟩ := mem_filter.mp (mem_filter.mp ha).1
    obtain ⟨d,ho⟩ := PencilChart.open_at hm hp
    have h₁ : directionLoad RefinedGate S A p = 2 := ite_eq_right (fun h => hn h.1)
    have h₂ : directionLoad RefinedGate S (flip (S \ A) p) p = 2 := by
      rw [directionLoad,flip_flip,good_antipode hm]
      exact ite_eq_right (fun h => hn h.2)
    have ht := d.four_open RefinedGate hs ha ho
    rw [h₁,h₂] at ht
    refine ⟨d.sweep,?_⟩
    simp only [Sweep.OpenCost,Sweep.openCuts_broken _ hc]
    omega
  · obtain ⟨A,ha,x,hx,hxp,hn⟩ := turn_obstruction hs hp hc
    obtain ⟨hm,hp⟩ := mem_filter.mp (mem_filter.mp ha).1
    have hg : Good S A := by_contra fun h => hc ⟨A,hm,hp,h⟩
    obtain ⟨d,ho⟩ := PencilChart.open_at hm hp
    have ht := d.opening_saved hs ha ho hg hx hxp hn
    refine ⟨d.sweep,?_⟩
    simp only [Sweep.OpenCost,Sweep.openCuts_intact _ hc]
    omega

theorem four_credit (hs : Spans S) :
    ∃ (c : ArrangementRuns S) (discount : Point → ℕ),
      (∀ p ∈ S, ∃ w : Sweep S p, w.OpenCost ∧ discount p = w.fourShort) ∧
      4 * total c.system.pivots Pivot.charge + (∑ p ∈ S, (discount p : ℤ)) ≤
        4 * ((∑ p ∈ S, (refinedLoadAt S p : ℤ)) +
          2 * (defects S : ℤ) - 8 * (mass S : ℤ)) := by
  have hr (p : Point) : ∃ (d : ℕ) (L : List Run), p ∈ S →
      (∃ w : Sweep S p, w.OpenCost ∧ d = w.fourShort) ∧ (∀ v ∈ L, v.Valid S p) ∧
      4 * (8*L.length + (S.erase p \ System.union (L.map Run.partners)).card + 8*massAt S p) +
        d ≤ 4 * (refinedLoadAt S p + defectDegree S p) := by
    by_cases hp : p ∈ S
    · obtain ⟨w,hw⟩ := open_cost_exists hs hp
      obtain ⟨L,hL,hl⟩ := w.average_rebate hs hp hw
      exact ⟨_,_,fun _ => ⟨⟨w,hw,rfl⟩,hL,hl⟩⟩
    · exact ⟨0,[],fun h => (hp h).elim⟩
  choose d L h using hr
  let c : ArrangementRuns S := ⟨L,fun p hp => (h p hp).2.1⟩
  refine ⟨c,d,fun p hp => (h p hp).1,?_⟩
  have hc : (∑ p ∈ S, (4 * (c.system.pivot p).charge + (d p : ℤ))) ≤
      ∑ p ∈ S, 4 * ((refinedLoadAt S p : ℤ) + (defectDegree S p : ℤ) - 8 * (massAt S p : ℤ)) := by
    apply sum_le_sum
    intro p hp
    rw [ArrangementRuns.charge]
    have := (h p hp).2.2
    dsimp only [c]
    omega
  have hd : (∑ p ∈ S, (defectDegree S p : ℤ)) = 2 * (defects S : ℤ) := by
    rw [← Nat.cast_sum,sum_defectDegree,Nat.cast_mul,Nat.cast_ofNat]
  have hm : (∑ p ∈ S, (massAt S p : ℤ)) = (mass S : ℤ) := by
    rw [← Nat.cast_sum,sum_massAt]
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_add_distrib,← mul_sum,hd,hm] at hc
  rw [System.total_charge]
  exact hc

end Orchard.Dual

#print axioms Orchard.Dual.Sweep.open_rebate
#print axioms Orchard.Dual.Sweep.average_rebate
#print axioms Orchard.Dual.open_cost_exists
#print axioms Orchard.Dual.four_credit
