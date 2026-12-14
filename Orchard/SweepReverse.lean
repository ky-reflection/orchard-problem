import Orchard.Sweep

/-!
# Traversing a real sweep in reverse order

Reversing the directions interchanges the endpoint tests. The chamber
signs are unchanged within each gap.
-/

noncomputable section
open scoped Classical

namespace Orchard.Dual.Sweep

variable {S : Finset Point} {p : Point} (w : Sweep S p)

def reverse : Sweep S p where
  m := w.m
  L i := w.L (w.m-1-i)
  A i := w.A (w.m-2-i)
  distinct _ _ hi hj hn := w.distinct _ _ (by omega) (by omega) (by omega)
  line _ hi := w.line _ (by omega)
  cover q hq := by
    obtain ⟨i,hi,he⟩ := w.cover q hq
    exact ⟨w.m-1-i,by omega,by rwa [show w.m-1-(w.m-1-i) = i by omega]⟩
  wall _ hi := w.wall _ (by omega)
  inj _ _ hi hj he := by
    have := w.inj _ _ (by omega) (by omega) he
    omega
  left i hi := by
    rw [show w.m-1-i = w.m-2-i+1 by omega]
    exact w.right _ (by omega)
  right i hi := by
    rw [show w.m-1-(i+1) = w.m-2-i by omega]
    exact w.left _ (by omega)
  step i hi t ht he := by
    let j := w.m-2-(i+1)
    have h := w.step j (by dsimp [j]; omega) t ht he
    have h₁ : w.m-2-i = j+1 := by dsimp [j]; omega
    have h₂ : w.m-1-(i+1) = j+1 := by dsimp [j]; omega
    rw [h₁,h₂,h]
    split <;> simp [j]
  fixed _ hi := w.fixed _ (by omega)

end Orchard.Dual.Sweep

#print axioms Orchard.Dual.Sweep.reverse
