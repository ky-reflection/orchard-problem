import Orchard.ArcAllowance
import Orchard.FamilyQuote

/-!
# The strip table at density cutoff 85

All widths above the line cap have a smooth support. The table
starts at 33 columns and includes both endpoints of the size range.
-/

namespace Orchard.RealRows

def table85 : Quote := ⟨19,31,23,32,103,1280⟩

set_option maxRecDepth 60000
set_option maxHeartbeats 35000000

theorem table85_lines :
    ∀ m : Fin 33, 5 ≤ m.val →
      2*m.val*19 + 2*m.val*8 ≤ 1280 + (2*m.val-8)*table85.score m.val := by
  decide +kernel

theorem table85_curves :
    ∀ i : Fin 19, ∀ j : Fin 17,
      let a := 85+i.val
      let m := 33+j.val
      2*m+4 ≤ a →
      2*m*19 + arcAllowance a m 31 23 ≤
        1280 + 2010*(a-85)/a + (2*m-8)*table85.score m := by
  decide +kernel

theorem table85_checks :
    FamilyQuote table85 (fun a m => arcAllowance a m 31 23) 85 2010 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_⟩
  · intro m hm
    change 2*m*8+40*19 ≤ 1280 + (2*m-8)*(min 31 m-23)
    by_cases h : m < 31
    · have ht : ∀ i : Fin 31, 2*i.val*8+40*19 ≤ 1280 + (2*i.val-8)*(min 31 i.val-23) := by decide +kernel
      exact ht ⟨m,h⟩
    rw [min_eq_left (by omega)]
    omega
  · intro m hm hu
    change m ≤ 32 at hu
    exact table85_lines ⟨m,by omega⟩ hm
  · intro a m ha hu hs hm he
    change a ≤ 103 at hu
    change 32 < m at hs
    have h := table85_curves ⟨a-85,by omega⟩ ⟨m-33,by omega⟩
    dsimp only at h
    rw [show 85+(a-85) = a by omega,show 33+(m-33) = m by omega] at h
    exact h he
  · intro m hs hm he
    change 32 < m at hs
    change 103*(19+8) ≤ 2*1280 + (2*m-8)*(min 31 m-23)
    rw [min_eq_left (by omega)]
    omega

end Orchard.RealRows

#print axioms Orchard.RealRows.table85_lines
#print axioms Orchard.RealRows.table85_curves
#print axioms Orchard.RealRows.table85_checks
