import Orchard.ArcRangeBand

/-!
# Rounded prices through the last small complement

For n above 323 an endpoint expansion works over the entire interval
from 63 to 114. Below that point rounding matters in the two lowest
sizes, so keep the exact residue and the price of each exterior pivot.
-/

namespace Orchard.ArcRange

open OrchardDeepCut (f numbers belongs)
set_option maxRecDepth 60000
set_option maxHeartbeats 400000000

variable {n k : Int}

def bill (n k : Int) : Int :=
  let m := n-k
  ((8*m+8)/9)*k+m*min (m-1) (k+8)-k*(k-1)

theorem residual :
    (numbers 282 323).all (fun n =>
      (numbers 63 114).all (fun k =>
        decide (90*f n-288 < bill n k ∨ 3*k+offset n ≤ n-k ∨
          (n=283 ∧ (k=66 ∨ k=67))))) = true := by decide +kernel

theorem price_high (hn : 324 ≤ n) (hk : 63 ≤ k) (hu : k ≤ 114) :
    90*f n-288 < bill n k := by
  have h₀ := Int.mul_le_mul_of_nonneg_right
    (show 8*(n-k) ≤ 9*((8*(n-k)+8)/9) by omega) (show 0 ≤ k by omega)
  have h₁ := Int.mul_nonneg (show 0 ≤ n-324 by omega) (show 0 ≤ 17*k-738 by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ k-63 by omega) (show 0 ≤ 3807-26*k by omega)
  have he : 9*bill n k-9*(90*n-648) =
      6561+(n-324)*(17*k-738)+(k-63)*(3807-26*k)+
        (9*((8*(n-k)+8)/9)*k-8*(n-k)*k) := by
    unfold bill
    dsimp only
    rw [Int.min_eq_right (show k+8 ≤ n-k-1 by omega)]
    grind
  unfold f
  split <;> omega

theorem price_cases (hn : 282 ≤ n) (hk : 63 ≤ k) (hu : k ≤ 114)
    (hb : bill n k ≤ 90*f n-288)
    (ha : n ≤ 323 → n-k < 3*k+offset n) :
    n=283 ∧ (k=66 ∨ k=67) := by
  by_cases hh : n ≤ 323
  · obtain h|h|h := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp residual n (belongs hn hh)) k (belongs hk hu))
    · omega
    · have := ha hh
      omega
    exact h
  have := price_high (n := n) (by omega) hk hu
  omega

end Orchard.ArcRange

#print axioms Orchard.ArcRange.residual
#print axioms Orchard.ArcRange.price_high
#print axioms Orchard.ArcRange.price_cases
