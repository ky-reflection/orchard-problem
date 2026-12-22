import Orchard.ArcAllowance
import Orchard.FamilyQuote

/-!
# The strip table at density cutoff 89

All widths above the line cap have a smooth support. The table
starts at 33 columns and includes both endpoints of the size range.
-/

namespace Orchard.RealRows

def table89 : Quote := ⟨17,31,23,32,103,1168⟩

set_option maxRecDepth 60000
set_option maxHeartbeats 35000000

theorem table89_lines :
    ∀ m : Fin 33, 5 ≤ m.val →
      2*m.val*17 + 2*m.val*8 ≤ 1168 + (2*m.val-8)*table89.score m.val := by
  decide +kernel

theorem table89_curves :
    ∀ i : Fin 15, ∀ j : Fin 17,
      let a := 89+i.val
      let m := 33+j.val
      2*m+4 ≤ a →
      2*m*17 + arcAllowance a m 31 23 ≤
        1168 + 1980*(a-89)/a + (2*m-8)*table89.score m := by
  decide +kernel

theorem table89_checks :
    FamilyQuote table89 (fun a m => arcAllowance a m 31 23) 89 1980 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_⟩
  · intro m hm
    change 2*m*8+40*17 ≤ 1168 + (2*m-8)*(min 31 m-23)
    by_cases h : m < 31
    · have ht : ∀ i : Fin 31, 2*i.val*8+40*17 ≤ 1168 + (2*i.val-8)*(min 31 i.val-23) := by decide +kernel
      exact ht ⟨m,h⟩
    rw [min_eq_left (by omega)]
    omega
  · intro m hm hu
    change m ≤ 32 at hu
    exact table89_lines ⟨m,by omega⟩ hm
  · intro a m ha hu hs hm he
    change a ≤ 103 at hu
    change 32 < m at hs
    have h := table89_curves ⟨a-89,by omega⟩ ⟨m-33,by omega⟩
    dsimp only at h
    rw [show 89+(a-89) = a by omega,show 33+(m-33) = m by omega] at h
    exact h he
  · intro m hs hm he
    change 32 < m at hs
    change 103*(17+8) ≤ 2*1168 + (2*m-8)*(min 31 m-23)
    rw [min_eq_left (by omega)]
    omega

end Orchard.RealRows

#print axioms Orchard.RealRows.table89_lines
#print axioms Orchard.RealRows.table89_curves
#print axioms Orchard.RealRows.table89_checks
