import Orchard.ClipAccount

/-!
# Allowances for the two arcs of a strip

The two first contacts may be absent, may be on different
strings of partners, or may close one string into an entire
orbit. For contacts on different strings the running parameter
is the distance between the two partners through the pivot.
-/

namespace Orchard.RealRows

def arcSeparate (A u T B h : ℕ) :=
  let z := min (3*h) (4*A-3*h)
  if h+4 ≤ A then clipPair T B ((z+u-9)/4) ((z-6)/2) else 0

def arcSplit (A u T B : ℕ) :=
  let L := List.range (A/2+1)
  max (L.map fun i => arcSeparate A u T B (2*i)).sum
    (L.map fun i => arcSeparate A u T B (2*i+1)).sum

def arcEnd (m u T B i : ℕ) := clipValue T B (2*min i (m-1-i)+u-1)

def arcMixed (A m u T B : ℕ) :=
  max (if 6 ≤ u then m*((T-B)+clipValue T B (A/4)) else 0)
    (m*clipValue T B ((m+u)/2) + ((List.range m).map (arcEnd m u T B)).sum)

def arcLocal (A m u T B : ℕ) :=
  max (2*m*clipValue T B u)
    (max (((List.range m).map (clipOutside u T B)).sum)
      (max (arcSplit A u T B) (arcMixed A m u T B)))

def arcAllowance (A m T B : ℕ) :=
  let u := A-2*m
  min (2*m*clipValue T B ((A-3)/2))
    (if m ≤ u then 2*m*(T-B) else arcLocal A m u T B)

end Orchard.RealRows
