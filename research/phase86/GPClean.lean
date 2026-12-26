import research.phase86.GPWindow
namespace OrchardAudit86.GP.Arc
open Finset Orchard
open scoped Classical
noncomputable section

structure Clean (S : Finset Point) (z : Point) (D : Finset ℝ) : Prop where
  sparse : ∀ d ∈ D, (S.filter fun x => x.1 ≠ z.1 ∧ radial z x = d).card ≤ 2
  full : ∀ a ∈ D, ∀ b ∈ D, ∀ x ∈ S, x.1 ≠ z.1 →
    a ≤ radial z x → radial z x ≤ b → radial z x ∈ D

def starts (S X : Finset Point) (R : Point → ℕ) (m L : ℕ) :=
  X.filter (fun p => ∃ z D T, Block R X p z D m L T ∧ Clean S z D)

#print axioms starts
end
end OrchardAudit86.GP.Arc
