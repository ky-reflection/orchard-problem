import research.phase86.GPPhysical
import research.phase86.GPSchedule

namespace OrchardAudit86.GP
open Finset
variable {C P T : Type*}

/-- The schedule interface uses only actual event and ticket subsets.
n is the number of original labels. A schedule may repeat a ticket. -/
def Routing (S : Finset C) (g : PoleTable C P T) (n : ℕ) : Prop :=
  ∀ U ⊆ S, ∀ V ⊆ g.tickets, (∀ x ∈ U, ∀ u, Uses g x u → u ∈ V) →
  ∀ B : ℕ, 1 ≤ B → ∃ (q : Timeline T) (e : Timeline.Events C),
    q.Sorted B 6 ∧ q.Realizes e g U ∧
    B*q.N ≤ 8*(2*B*V.card + n^2 + n*B)
end OrchardAudit86.GP
