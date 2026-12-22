import Orchard.CrossCut

/-!
# Excluding the last population by the exact defect cut

Only the defects between the two sets are used for the exterior
correction. The sum of degrees inside includes all of these.
-/

noncomputable section
open Finset
open scoped Classical

namespace Orchard.RealRows.ArrangementRuns
open OrchardPlane (Form)
open OrchardTail (Pivot)
open OrchardLosses (total)

variable {S : Finset Point} {F : Form ℝ} (c : ArrangementRuns S)

theorem population101 (hv : Violates S) (hn : 815 ≤ S.card) (hl : maxLine S ≤ 37)
    (hb : total c.system.pivots Pivot.charge + 648 ≤
      90 * ((S.card : ℤ) - (highPoints S).card)) (hf : F.full) (hg : F.noLine) :
    (zeroSet S F).card ≤ 101 := by
  have ht := c.population102 hv hn hl hb hf hg
  by_contra! h
  have he : (zeroSet S F).card = 102 := by omega
  let A := zeroSet S F
  have ha : A ⊆ S := fun _ hx => (mem_zeroSet.mp hx).1
  have ho := sum_le_sum (s := S \ A) fun _ hp => c.off102 hn hf hg he hp
  have hi := sum_le_sum (s := A) fun _ hp => c.in102 hv hn hl hb (ha hp)
  have hu : (∑ p ∈ A, if p ∈ highPoints S then (270:ℤ) else 0) ≤
      270 * ((highPoints S).card:ℤ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hm : A.filter (fun p => p ∈ highPoints S) ⊆ highPoints S :=
      fun _ hx => (mem_filter.mp hx).2
    have := card_le_card hm
    omega
  have hc : (∑ p ∈ S \ A, (defectNeighbors S p ∩ A).card) = cut S A := by
    rw [← card_defectBlock sdiff_subset,card_defectBlock_swap,cut]
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum,← Nat.cast_sum,hc,
    card_sdiff_of_subset ha] at ho
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum,sum_degree_cut ha,
    sum_add_distrib,← mul_sum] at hi
  rw [System.total_charge,← sum_sdiff ha] at hb
  change A.card = 102 at he
  omega

theorem smooth101 (hv : Violates S) (hn : 815 ≤ S.card) (hl : maxLine S ≤ 37)
    (hb : total c.system.pivots Pivot.charge + 648 ≤
      90 * ((S.card : ℤ) - (highPoints S).card)) (hf : F.full) (hg : F.noLine) :
    (smoothSet S F).card ≤ 101 := by
  have := c.population101 hv hn hl hb hf hg
  have := smooth_add_singular S F
  omega

end Orchard.RealRows.ArrangementRuns

#print axioms Orchard.RealRows.ArrangementRuns.population101
#print axioms Orchard.RealRows.ArrangementRuns.smooth101
