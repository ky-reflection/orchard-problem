import Orchard.SweepMirror
import Orchard.DualSweep
import Orchard.RunPartition

/-!
# Choosing the cheaper sweep

For any prescribed radius the two sweeps use disjoint sets of
positive chambers. Their combined number of failures is at most half
the number of incident failed chambers. The cheaper sweep thus needs
at most one quarter of the incident error count.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.Dual
open RealRows (gapCost)

variable {S : Finset Point} {p : Point} {i : ℕ}

namespace Sweep

variable (w : Sweep S p) (d : ℕ)

def badGaps : Finset ℕ :=
  (Finset.range (w.m-1)).filter fun i => ¬ Patch S (w.A i) d

theorem badGaps_mem : i ∈ w.badGaps d ↔ i+1 < w.m ∧ ¬ Patch S (w.A i) d := by
  simp only [badGaps,mem_filter,mem_range]
  exact and_congr_left' (by omega)

theorem bad_subset : (w.badGaps d).image w.A ⊆ positiveFailures S d p := by
  intro A hA
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
  obtain ⟨hi,hn⟩ := (w.badGaps_mem d).mp hi
  obtain ⟨ha,hp⟩ := w.wall i hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hn⟩,hp⟩,w.fixed i hi⟩

theorem bad_card :
    ((w.badGaps d).image w.A).card = gapCost w.m (fun i => Patch S (w.A i) d) := by
  apply card_image_of_injOn
  intro i hi j hj he
  exact w.inj i j ((w.badGaps_mem d).mp hi).1 ((w.badGaps_mem d).mp hj).1 he

theorem bad_sum :
    gapCost w.m (fun i => Patch S (w.A i) d) +
      gapCost w.mirror.m (fun i => Patch S (w.mirror.A i) d) ≤
      (positiveFailures S d p).card := by
  have hd : Disjoint ((w.badGaps d).image w.A) ((w.mirror.badGaps d).image w.mirror.A) := by
    apply disjoint_left.mpr
    intro A ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,he⟩ := mem_image.mp hb
    exact w.disjoint_mirror ((w.badGaps_mem d).mp hi).1
      ((w.mirror.badGaps_mem d).mp hj).1 he.symm
  have hc := card_le_card (union_subset (w.bad_subset d) (w.mirror.bad_subset d))
  rwa [card_union_of_disjoint hd,w.bad_card,w.mirror.bad_card] at hc

theorem cheaper :
    4 * gapCost w.m (fun i => Patch S (w.A i) d) ≤ errors S d p ∨
    4 * gapCost w.mirror.m (fun i => Patch S (w.mirror.A i) d) ≤ errors S d p := by
  have := w.bad_sum d
  have := positiveFailures_le S d p
  omega

end Sweep

theorem quarter_sweep (hp : p ∈ S) (d : ℕ) :
    ∃ w : Sweep S p, 4*gapCost w.m (fun i => Patch S (w.A i) d) ≤ errors S d p := by
  obtain ⟨w⟩ := sweep_exists hp
  exact (w.cheaper d).elim (fun h => ⟨w,h⟩) (fun h => ⟨w.mirror,h⟩)

theorem quarter_total (S : Finset Point) (d : ℕ) :
    4 * (∑ p ∈ S, errors S d p / 4) ≤ cost S d := by
  rw [← count_errors,mul_sum]
  apply sum_le_sum
  intro p _
  omega

end Orchard.Dual

#print axioms Orchard.Dual.Sweep.bad_sum
#print axioms Orchard.Dual.quarter_sweep
#print axioms Orchard.Dual.quarter_total
