import Orchard.ArcAllowance
import Orchard.FamilyQuote

/-!
# The strip table at density cutoff 87

All widths above the line cap have a smooth support. The table
starts at 33 columns and includes both endpoints of the size range.
-/

namespace Orchard.RealRows

def table87 : Quote := ⟨15,30,23,32,103,1016⟩

set_option maxRecDepth 60000
set_option maxHeartbeats 35000000

theorem table87_lines :
    ∀ m : Fin 33, 5 ≤ m.val →
      2*m.val*15 + 2*m.val*7 ≤ 1016 + (2*m.val-8)*table87.score m.val := by
  decide +kernel

theorem table87_curves :
    ∀ i : Fin 17, ∀ j : Fin 17,
      let a := 87+i.val
      let m := 33+j.val
      2*m+4 ≤ a →
      2*m*15 + arcAllowance a m 30 23 ≤
        1016 + 1680*(a-87)/a + (2*m-8)*table87.score m := by
  decide +kernel

theorem table87_checks :
    FamilyQuote table87 (fun a m => arcAllowance a m 30 23) 87 1680 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_⟩
  · intro m hm
    change 2*m*7+40*15 ≤ 1016 + (2*m-8)*(min 30 m-23)
    by_cases h : m < 30
    · have ht : ∀ i : Fin 30, 2*i.val*7+40*15 ≤ 1016 + (2*i.val-8)*(min 30 i.val-23) := by decide +kernel
      exact ht ⟨m,h⟩
    rw [min_eq_left (by omega)]
    omega
  · intro m hm hu
    change m ≤ 32 at hu
    exact table87_lines ⟨m,by omega⟩ hm
  · intro a m ha hu hs hm he
    change a ≤ 103 at hu
    change 32 < m at hs
    have h := table87_curves ⟨a-87,by omega⟩ ⟨m-33,by omega⟩
    dsimp only at h
    rw [show 87+(a-87) = a by omega,show 33+(m-33) = m by omega] at h
    exact h he
  · intro m hs hm he
    change 32 < m at hs
    change 103*(15+7) ≤ 2*1016 + (2*m-8)*(min 30 m-23)
    rw [min_eq_left (by omega)]
    omega

end Orchard.RealRows

#print axioms Orchard.RealRows.table87_lines
#print axioms Orchard.RealRows.table87_curves
#print axioms Orchard.RealRows.table87_checks
