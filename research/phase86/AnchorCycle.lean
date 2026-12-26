import research.phase86.AnchorGauge

namespace OrchardAudit86.Anchor
open Finset
open scoped Classical
noncomputable section

open Orchard Weave APGeo Hole
variable {S : Finset Point}

/-- One cyclic permutation of the same homogeneous coordinate basis. -/
structure Transition (C D : Gauge S) : Prop where
  p : C.P = D.R
  q : C.Q = D.P
  r : C.R = D.Q
  x : ∀ a ∈ S, ∀ t, C.F.lab a = vert t → D.F.lab a = APGeo.diag (-t)
  y : ∀ a ∈ S, ∀ t, C.F.lab a = horiz t → D.F.lab a = vert t
  z : ∀ a ∈ S, ∀ t, C.F.lab a = APGeo.diag t → D.F.lab a = horiz (-t)

def cycle : Rot → Rot
  | .xy => .yz
  | .yz => .zx
  | .zx => .xy

structure Atlas (S : Finset Point) where
  C : Rot → Gauge S
  next : ∀ r, Transition (C r) (C (cycle r))

def Calibrated (G : Tiny S) (E : Atlas S) : Prop :=
  G.axisP = (E.C .xy).P ∧ G.axisQ = (E.C .xy).Q ∧ G.axisR = (E.C .xy).R ∧
  (E.C .xy).F.lab (G.P 0) = vert 0 ∧ (E.C .xy).F.lab (G.Q 0) = horiz 0 ∧
  (E.C .xy).F.lab (G.P 1) = vert 1

end
end OrchardAudit86.Anchor
