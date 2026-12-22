import Orchard.PencilProjection

/-!
# Numerical bounds for a closed grid in a real cubic pencil

The marked-direction estimate is valid for every integer threshold
at least two. The bound can also be rounded separately at each
exterior point before summing.
-/

noncomputable section
open scoped Classical
open Finset OrchardPencil

namespace Orchard

theorem GridTotal.allowance {h k t T : ℤ} (hg : GridTotal h k t T) (ht : 2 ≤ t) :
    2*t*T ≤ k*OrchardPencil.allowance h t := by
  obtain ⟨L,r,_,hr,hm,hc,hb⟩ := hg
  have hp := rank_sum hb ht
  have h₁ := Int.mul_le_mul_of_nonneg_left hm (show 0 ≤ t by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*t-1 by omega)
  unfold OrchardPencil.allowance
  linarith only [hp,h₁,h₂,hc]

namespace ProjectiveCubic

open RealRows Restoration

variable {C : Curve} {P : Finset (Pt C)} {S : Finset Point} {t z : ℤ}

theorem GridClosed.pencil_bound (hc : GridClosed P) (E : Point)
    (he : C.F.value E.1 E.2 ≠ 0) (ht : 2 ≤ t) :
    2*t*(gridDirections P (gridDirection E)).card ≤ P.card+6*t-3+t*(t-1)*(t-2) := by
  simpa only [one_mul,OrchardPencil.allowance] using (hc.pencil E he t).allowance ht

theorem GridClosed.pencil_five (hc : GridClosed P) (E : Point)
    (he : C.F.value E.1 E.2 ≠ 0) :
    10*(gridDirections P (gridDirection E)).card ≤ P.card+87 := by
  have := hc.pencil_bound E he (by norm_num : (2:ℤ) ≤ 5)
  omega

theorem GridClosed.rounded (hc : GridClosed P) (E : Point) (ht : 2 ≤ t)
    (hz : OrchardPencil.allowance P.card t < 2*t*(z+1)) :
    ((gridMarks P E).card:ℤ) ≤ z := by
  have hp := (hc.gridMarks_total E t).allowance ht
  rw [one_mul] at hp
  by_contra! h
  exact (hp.trans_lt hz).not_ge (Int.mul_le_mul_of_nonneg_left (show z+1 ≤ _ by omega)
    (show 0 ≤ 2*t by omega))

theorem pencil_rounded_estimate (o : Pt C) (ht : 2 ≤ t)
    (hz : OrchardPencil.allowance P.card t < 2*t*(z+1)) :
    letI := asGroup o (medial C)
    CompletionClosed (star o o) P →
    ((twos S (retained (smoothSet S C.F) (label o) P)).card : ℤ) ≤
      (S \ smoothSet S C.F).card * z := by
  let _ := asGroup o (medial C)
  intro hc
  have hh := Int.ofNat_le.mpr
    ((card_le_card (grid_cover o (medial C) S hc)).trans card_biUnion_le)
  rw [Nat.cast_sum] at hh
  have hd := gridClosed_of_completion o hc
  apply hh.trans
  have hs := Finset.sum_le_sum (s := S \ smoothSet S C.F) (fun E _ => hd.rounded E ht hz)
  rwa [sum_const,nsmul_eq_mul] at hs

end ProjectiveCubic
end Orchard

#print axioms Orchard.GridTotal.allowance
#print axioms Orchard.ProjectiveCubic.GridClosed.pencil_bound
#print axioms Orchard.ProjectiveCubic.GridClosed.pencil_five
#print axioms Orchard.ProjectiveCubic.pencil_rounded_estimate
