import research.translation.SweepMovement

namespace OrchardAudit86.GP.Rich
open Finset Orchard Orchard.RealRows.TheoremC
open scoped Classical

noncomputable section

/-- A is the label type. The value hit a is the set of event points on track a.
The image may identify several tracks with the same trace. -/
structure Sweep (A : Type*) where
  labels : Finset A
  events : Finset Point
  hit : A → Finset Point
  sub : ∀ a ∈ labels, hit a ⊆ events

namespace Sweep
variable {A : Type*} (s : Sweep A)

def I : ℕ := ∑ a ∈ s.labels, (s.hit a).card
def F : Finset (Finset Point) := s.labels.image s.hit

def rich (k : ℕ) : Prop :=
  ∀ p ∈ s.events, k ≤ (s.labels.filter fun a => p ∈ s.hit a).card

def pair (P : ℕ) : Prop :=
  ∀ p q : Point, p ≠ q →
    (s.labels.filter fun a => p ∈ s.hit a ∧ q ∈ s.hit a).card ≤ P

abbrev Ranking (V : ℕ) :=
  ParamRanking s.F s.events.card s.I s.labels.card (V * s.labels.card ^ 2)

end Sweep
end
end OrchardAudit86.GP.Rich
