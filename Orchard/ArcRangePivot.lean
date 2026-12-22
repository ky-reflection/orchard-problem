import Orchard.ArcRangeReal
import Orchard.ArcRangeRefine
import Orchard.ArcRangeParity

/-!
# The small-complement theorem with pivot parity

For a complement from 63 to 115 the two rounded prices leave just
41 angular rows. All of them satisfy the refined angular check.
The argument includes the singular original in the complement.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard

namespace ArcRange

open OrchardDeepCut (f numbers belongs)

set_option maxRecDepth 60000
set_option maxHeartbeats 500000000

def parityBill (n k : ℤ) : ℤ :=
  let m := n-k
  parityPrice n ((8*m+8)/9)*k+m*parityPrice n (min (m-1) (k+8))-k*(k-1)

def pivotFrame (n m : ℤ) : OrchardFibre.Frame :=
  let k := n-m
  let r := 3*m-4*k-20
  let H := m-7
  ⟨n,m,r,min ((H-1)/2) ((7*r-1)/30),2*k+9,H⟩

theorem pivot_rows :
    (numbers 282 323).all (fun n =>
      (numbers 63 115).all (fun k =>
        decide (90*f n-288 < parityBill n k) || refineCheck (pivotFrame n (n-k)))) = true := by
  decide +kernel

theorem pivot_high {n k : ℤ} (hn : 324 ≤ n) (hk : 63 ≤ k) (hu : k ≤ 115) :
    90*f n-288 < parityBill n k := by
  have h₀ := Int.mul_le_mul_of_nonneg_right
    (show 8*(n-k) ≤ 9*parityPrice n ((8*(n-k)+8)/9) by unfold parityPrice; omega)
    (show 0 ≤ k by omega)
  have ha := Int.mul_le_mul_of_nonneg_left
    (show k+8 ≤ parityPrice n (min (n-k-1) (k+8)) by unfold parityPrice; omega)
    (show 0 ≤ n-k by omega)
  have h₁ := Int.mul_nonneg (show 0 ≤ n-324 by omega) (show 0 ≤ 17*k-738 by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ k-63 by omega) (show 0 ≤ 3807-26*k by omega)
  have hf : f n ≤ n-4 := by unfold f; split <;> omega
  unfold parityBill
  dsimp only
  linarith only [h₀,ha,h₁,h₂,hf]

theorem pivot_check {n k : ℤ} (hn : 282 ≤ n) (hk : 63 ≤ k) (hu : k ≤ 115)
    (hp : parityBill n k ≤ 90*f n-288) : refineCheck (pivotFrame n (n-k)) = true := by
  have hb : n ≤ 323 := by
    by_contra! h
    exact hp.not_gt (pivot_high (by omega) hk hu)
  have hh := List.all_eq_true.mp (List.all_eq_true.mp pivot_rows n (belongs hn hb))
    k (belongs hk hu)
  exact (Bool.or_eq_true_iff.mp hh).resolve_left (fun h => hp.not_gt (of_decide_eq_true h))

end ArcRange

open RealRows ProjectiveCubic ArcRange

variable {S : Finset Point} {F : OrchardPlane.Form ℝ}

theorem Violates.parity_bill (hv : Violates S) (hf : F.full) (hl : F.noLine)
    (hn : 12 ≤ S.card) :
    parityBill S.card (S \ smoothSet S F).card ≤ 90*OrchardDeepCut.f S.card-288 := by
  have hh : ((S.card:ℤ)-(S \ smoothSet S F).card) = (smoothSet S F).card := by
    have := card_sdiff_add_card_eq_card (smoothSet_subset S F)
    omega
  have hr := hv.paired_parity hf hl hn
  dsimp only at hr
  unfold parityBill
  dsimp only
  rw [hh]
  have := hv.budget
  unfold OrchardDeepCut.f
  omega

theorem angular_pivot_upper (hf : F.full) (hl : F.noLine) (hn : 282 ≤ S.card)
    (hk : (S \ smoothSet S F).card ≤ 115) : triples S ≤ formula S.card := by
  by_cases hb : (S \ smoothSet S F).card ≤ 62
  · exact angular_small_upper hf hl hn hb
  by_contra! hv
  have hh : ((S.card:ℤ)-(S \ smoothSet S F).card) = (smoothSet S F).card := by
    have := card_sdiff_add_card_eq_card (smoothSet_subset S F)
    omega
  have hp := Violates.parity_bill hv hf hl (by omega)
  have ht := pivot_check (by omega) (by omega) (by omega) hp
  rw [hh] at ht
  let C : Curve := ⟨F,hf,hl⟩
  let _ := infinite_points C
  obtain ⟨o⟩ := (inferInstance : Nonempty (Pt C))
  exact excludeRefined ht (angular_pattern o hv rfl rfl
    (ready (of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1)))

end Orchard

#print axioms Orchard.ArcRange.pivot_rows
#print axioms Orchard.ArcRange.pivot_high
#print axioms Orchard.Violates.parity_bill
#print axioms Orchard.angular_pivot_upper
