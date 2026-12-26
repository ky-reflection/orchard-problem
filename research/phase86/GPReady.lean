import research.phase86.GPRunTotal
import research.phase86.PoleStepCross

namespace OrchardAudit86.GP.Arc
open Finset Orchard Orchard.RealRows Orchard.RealRows.TheoremC Weave
open scoped Classical
noncomputable section

def Clear (S : Finset Point) (d : Run) :=
  ∀ X : Finset Point, Support S X → ¬ d.partners ⊆ X

def Ready (S : Finset Point) (u h : ℕ) (p q : Point) :=
  ∃ D : Arm S p q (h+1), 2*u ≤ D.d.m ∧ Clear S D.d ∧
    ∀ i, Within h i → ∀ a ∈ ({D.Q i,D.R i} : Finset Point),
      ∃ W : Arm S a p h, 2*u ≤ W.d.m ∧ Clear S W.d

def centers (S : Finset Point) (u h : ℕ) :=
  (tripleLines S).filter fun l =>
    ∀ p ∈ pointsOn S l, ∀ q ∈ pointsOn S l, p ≠ q → Ready S u h p q

def Missing (S : Finset Point) (u h : ℕ) (p q : Point) :=
  p ≠ q ∧ ¬∃ D : Arm S p q (h+1), 2*u ≤ D.d.m

def Bad (S : Finset Point) (u h : ℕ) (p q : Point) :=
  p ≠ q ∧ ¬∃ D : Arm S p q (h+1), 2*u ≤ D.d.m ∧ Clear S D.d

#print axioms Clear
#print axioms Ready
#print axioms centers
end
end OrchardAudit86.GP.Arc
