import Std

/- Arithmetic lemmas used before the incidence certificate.
   The incidence estimates and the cubic group law are hypotheses. -/
namespace OrchardRange
set_option maxHeartbeats 8000000

theorem cyclic_count (n : Int) :
    6*(n*(n-3)/6+1) = n*n-3*n+2*(if n%3 = 0 then 3 else 1) := by
  let q := n/6
  have h : n = 6*q ∨ n = 6*q+1 ∨ n = 6*q+2 ∨ n = 6*q+3 ∨
      n = 6*q+4 ∨ n = 6*q+5 := by unfold q; omega
  rcases h with h|h|h|h|h|h
  · have e : n*(n-3) = 6*(6*(q*q)+(-3)*q+(0))+0 := by grind
    have e' : n*n = n*(n-3)+3*n := by grind
    split <;> omega
  · have e : n*(n-3) = 6*(6*(q*q)+(-1)*q+(-1))+4 := by grind
    have e' : n*n = n*(n-3)+3*n := by grind
    split <;> omega
  · have e : n*(n-3) = 6*(6*(q*q)+(1)*q+(-1))+4 := by grind
    have e' : n*n = n*(n-3)+3*n := by grind
    split <;> omega
  · have e : n*(n-3) = 6*(6*(q*q)+(3)*q+(0))+0 := by grind
    have e' : n*n = n*(n-3)+3*n := by grind
    split <;> omega
  · have e : n*(n-3) = 6*(6*(q*q)+(5)*q+(0))+4 := by grind
    have e' : n*n = n*(n-3)+3*n := by grind
    split <;> omega
  · have e : n*(n-3) = 6*(6*(q*q)+(7)*q+(1))+4 := by grind
    have e' : n*n = n*(n-3)+3*n := by grind
    split <;> omega

theorem pair_budget (n t O y X : Int) (h : n*(n-3)/6+1 < t)
    (hp : 6*t+2*(O+6*y+X) = n*(n-1)) :
    O+6*y+X ≤ n-4-(if n%3 = 0 then 2 else 0) := by
  have he := cyclic_count n
  have e : n*(n-1) = n*n-n := by grind
  split <;> split at he <;> omega

/-- Twice the difference of the two sides of the conic comparison. -/
def conicCost (n a y X : Int) : Int :=
  32*n+(2*n-8*y-X-2*a)*(a-16)+a*max 0 (2*a-34-X) -
  (174*n-1260-768*y-152*X)

theorem conic_cap (n a y X : Int) (_hn : 207 ≤ n) (hy : 0 ≤ y)
    (he : 7*y+X ≤ n) (hr : 2*a ≤ n+8) (h : conicCost n a y X ≤ 0) :
    a ≤ 86 := by
  apply Classical.byContradiction
  intro ha
  unfold conicCost at h
  by_cases has : a ≤ 112
  · have h₁ := Int.mul_nonneg (show 0 ≤ a-87 by omega)
      (show 0 ≤ n-282+309-2*a by omega)
    have h₂ := Int.mul_nonneg (show 0 ≤ 896-8*a by omega) hy
    by_cases hx : X ≤ 2*a-34
    · rw [show max 0 (2*a-34-X) = 2*a-34-X by omega] at h
      have h₃ := Int.mul_nonneg (show 0 ≤ 2*a-168 by omega)
        (show 0 ≤ 2*a-34-X by omega)
      have eq : 32*n+(2*n-8*y-X-2*a)*(a-16)+a*(2*a-34-X) -
          (174*n-1260-768*y-152*X) =
          246+2*((a-87)*(n-282+309-2*a))+(896-8*a)*y+
          (2*a-168)*(2*a-34-X) := by grind
      omega
    · rw [show max 0 (2*a-34-X) = 0 by omega] at h
      have h₃ := Int.mul_nonneg (show 0 ≤ 168-a by omega)
        (show 0 ≤ X-2*a+34 by omega)
      have eq : 32*n+(2*n-8*y-X-2*a)*(a-16)+a*0 -
          (174*n-1260-768*y-152*X) =
          246+2*((a-87)*(n-282+309-2*a))+(896-8*a)*y+
          (168-a)*(X-2*a+34) := by grind
      omega
  · have h₁ := Int.mul_nonneg (show 0 ≤ 3*a-161 by omega)
      (show 0 ≤ n-2*a+8 by omega)
    have h₂ := Int.mul_nonneg (show 0 ≤ 8*a-896 by omega)
      (show 0 ≤ n-X-7*y by omega)
    by_cases hx : X ≤ 2*a-34
    · rw [show max 0 (2*a-34-X) = 2*a-34-X by omega] at h
      have h₃ := Int.mul_nonneg (show 0 ≤ 6*a-280 by omega)
        (show 0 ≤ 2*a-34-X by omega)
      have eq : 7*(32*n+(2*n-8*y-X-2*a)*(a-16)+a*(2*a-34-X) -
          (174*n-1260-768*y-152*X)) =
          2*(29*a+938+(3*a-161)*(n-2*a+8))+(8*a-896)*(n-X-7*y)+
          (6*a-280)*(2*a-34-X) := by grind
      omega
    · rw [show max 0 (2*a-34-X) = 0 by omega] at h
      have h₃ := Int.mul_nonneg (show 0 ≤ 280+a by omega)
        (show 0 ≤ X-2*a+34 by omega)
      have eq : 7*(32*n+(2*n-8*y-X-2*a)*(a-16)+a*0 -
          (174*n-1260-768*y-152*X)) =
          2*(29*a+938+(3*a-161)*(n-2*a+8))+(8*a-896)*(n-X-7*y)+
          (280+a)*(X-2*a+34) := by grind
      omega

theorem large_cubic (n k : Int) (hn : 559 ≤ n) (hK : 6*(n-32) < 31*(k+1))
    (hp : 130 ≤ n-k → 2*((n-k)*(k+18)) ≤ 193*n-1402) :
    n-k ≤ 129 := by
  apply Classical.byContradiction
  intro ha
  have h₁ := hp (by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ k-102 by omega) (show 0 ≤ n-k-120 by omega)
  have eq : (n-k)*(k+18) = 120*(n-102)+(k-102)*(n-k-120) := by grind
  omega

/-- H(283,p) is at most H(282,p) with the divisibility saving.
    P = 100p, equation multiplied by 200. -/
theorem first_reference (P : Int) (h : 1800 ≤ P) :
    200*(283*283-45*283+266) - P*(19*283-142) ≤
    200*(282*282-45*282+266) - P*(19*282-142) + 2*(8800+19*P) := by omega

/-- m is the sum of the two actual path counts and B the sum
    of the two full cover prices. -/
theorem mean_paths (n A y X m B : Int) (hy : 0 ≤ y) (hx : 0 ≤ X)
    (hu : B ≤ 193*n-1402-800*y-150*X)
    (hl : 2*A*(n-A+36)-612-288*y-36*X+9*m ≤ B) :
    m ≤ (193*n-1402-2*A*(n-A+36)+612)/9 := by omega

end OrchardRange

#print axioms OrchardRange.cyclic_count
#print axioms OrchardRange.pair_budget
#print axioms OrchardRange.conic_cap
#print axioms OrchardRange.large_cubic
#print axioms OrchardRange.first_reference
#print axioms OrchardRange.mean_paths
