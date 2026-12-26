import research.phase86.GPArcMotion
import research.phase86.GPArcSection

/-! Candidate packets can be chosen independently for each starting point.
    The slots R have to be chosen just once per support, before the anchors. -/
namespace OrchardAudit86.GP.Arc
open Finset Orchard
open scoped Classical
noncomputable section

structure Slots (X : Finset Point) (R : Point → ℕ) : Prop where
  few : ∀ p ∈ X, R p < 3
  sectionAt : ∀ k, Section (X.filter fun p => R p = k)

def sameSide (right : Bool) (z p : Point) : Prop :=
  if right then z.1 < p.1 else p.1 < z.1

def inSlice (right : Bool) (z : Point) (l r : ℝ) (p : Point) : Prop :=
  sameSide right z p ∧ l ≤ radial z p ∧ radial z p ≤ r

structure Block (R : Point → ℕ) (X : Finset Point) (p z : Point)
    (D : Finset ℝ) (m L : ℕ) (T : Finset Point) : Prop where
  mem : p ∈ T
  sub : T ⊆ X
  size : T.card = m
  slot : ∀ u ∈ T, R u = R p
  left : ∀ u ∈ T, p.1 ≤ u.1
  fill : ∀ u ∈ T, ∀ v ∈ X, R v = R p → p.1 ≤ v.1 → v.1 ≤ u.1 → v ∈ T
  side : ∃ right : Bool, ∀ u ∈ T, sameSide right z u
  angles : ∀ u ∈ T, radial z u ∈ D
  diameter : ∀ u ∈ T, ∀ v ∈ T,
    gap (angleRank D (radial z u)) (angleRank D (radial z v)) ≤ L

end
end OrchardAudit86.GP.Arc
