import Orchard.CrossTerms

/-!
# Checking all strip lengths at the 875 boundary

The high pivot inequality is linear on the entire tail. The other
two inequalities are finite natural-number calculations.
-/

namespace Orchard.RealRows

def quote875 : Quote := ⟨16,34,23,37,101,1277⟩

set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

theorem quote875_lines :
    ∀ m : Fin 38, 5 ≤ m.val →
      2*m.val*16 + 2*m.val*11 ≤ 1277 + (2*m.val-8)*quote875.score m.val := by
  decide +kernel

theorem quote875_curves :
    ∀ m : Fin 49, 5 ≤ m.val →
      2*m.val*16 + quote875.localBound m.val ≤ 1277 + (2*m.val-8)*quote875.score m.val := by
  decide +kernel

theorem quote875_checks : quote875.Checks := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro m hm
    change 2*m*11 ≤ 1277 + (2*m-8)*(min 34 m-23)
    by_cases h : m < 34
    · omega
    rw [min_eq_left (by omega)]
    omega
  · intro m hm hu
    change m ≤ 37 at hu
    exact quote875_lines ⟨m,by omega⟩ hm
  · intro m hm hu
    change 2*m+4 ≤ 101 at hu
    exact quote875_curves ⟨m,by omega⟩ hm

end Orchard.RealRows

#print axioms Orchard.RealRows.quote875_lines
#print axioms Orchard.RealRows.quote875_curves
#print axioms Orchard.RealRows.quote875_checks
