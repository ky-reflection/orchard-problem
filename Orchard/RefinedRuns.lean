import Orchard.DirectionTests
import Orchard.RefinedRow

/-!
# Choosing runs under the refined turn budget

Antipodal symmetry preserves goodness of the intermediate chamber.
The directional selection lemma therefore pays for eight times the
number of cuts before the block partition adds its initial interval.
-/

noncomputable section
open scoped Classical

namespace Orchard.Dual
open RealRows (Run System gapCost)

variable {S A : Finset Point} {p : Point} {l : Set Point}

theorem RefinedOuter.antipode (h : RefinedOuter S A p l) (ha : A ∈ chambers S) :
    RefinedOuter S (S \ A) p l := by
  intro x hx he hm hB y hy hp' hne u hu
  rw [antipode_sides ha] at hx hy
  rw [antipode_flip _ hu.p_mem,good_antipode (flip_chamber hx)] at hB
  obtain ⟨hg,ht⟩ := h x hx he hm hB y hy hp' hne u hu
  dsimp only
  rw [antipode_flip _ hu.p_mem,antipode_flip _ hu.r_mem]
  refine ⟨hg.antipode,?_⟩
  intro z hz hu' hy'
  rw [antipode_sides hg.1.1] at hz
  rw [antipode_flip _ (sides_subset _ _ hz)]
  exact (ht _ hz hu' hy').antipode

theorem RefinedGate.antipode (h : RefinedGate S A p l) (hp : p ∈ S) : RefinedGate S (S \ A) p l := by
  obtain ⟨ha,hb,ht,ht',hu⟩ := h
  rw [RefinedGate,antipode_flip _ hp]
  exact ⟨ha.antipode,hb.antipode,ht.antipode ha.1.1,ht'.antipode hb.1.1,hu.antipode ha.1.1⟩

theorem refined_symmetric : SymmetricTest RefinedGate := by
  intro S A p ha hp l
  refine ⟨fun h => ?_,fun h => h.antipode hp⟩
  have h' := h.antipode hp
  rwa [double_antipode ha] at h'

theorem best_refined (hp : p ∈ S) :
    ∃ w : Sweep S p, 8*gapCost w.m (fun i => RefinedGate S (w.A i) p (w.L (i+1))) ≤
      refinedLoadAt S p :=
  best_direction refined_symmetric hp

theorem refined_runs (hs : Spans S) (hp : p ∈ S) :
    ∃ L : List Run, (∀ v ∈ L, v.Valid S p) ∧
      8*L.length + (S.erase p \ System.union (L.map Run.partners)).card ≤
        8*(refinedLoadAt S p / 8 + 1) + defectDegree S p := by
  obtain ⟨w,hw⟩ := best_refined hp
  obtain ⟨L,hL,hc⟩ := w.strips_refined hs hp
  exact ⟨L,hL,by omega⟩

end Orchard.Dual

#print axioms Orchard.Dual.refined_symmetric
#print axioms Orchard.Dual.best_refined
#print axioms Orchard.Dual.refined_runs
