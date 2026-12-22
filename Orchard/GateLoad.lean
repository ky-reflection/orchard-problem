import Orchard.SweepGate

/-!
# The two directional tests at an oriented chamber side

If the central pair of chambers fails, both directions are charged.
Otherwise each of the two noncentral sides designates one endpoint,
and only failed directional tests are counted.
-/

noncomputable section
open scoped Classical

namespace Orchard.Dual

def gateLoad (S A : Finset Point) (p : Point) : ℕ :=
  if Good S A ∧ Good S (flip A p) then
    (((sides S A).erase p).filter fun x => ¬ Gate S A p (line p x)).card
  else 2

end Orchard.Dual
