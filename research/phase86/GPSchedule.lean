import research.phase86.GP
import Mathlib.Tactic.FieldSimp

/-! Sorting pieces by band and first time. The input bands may have gaps.
    Repeated tickets are allowed and are deduplicated again inside each block. -/
namespace OrchardAudit86.GP
open Finset
noncomputable section

structure Timeline (T : Type*) where
  N : ℕ
  band : ℕ → ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  ticket : ℕ → T

namespace Timeline
variable {C P T : Type*}
variable (q : Timeline T)

def active (b t : ℕ) : Finset ℕ :=
  (range q.N).filter fun i => q.band i = b ∧ q.lo i ≤ t ∧ t ≤ q.hi i

structure Sorted (B D : ℕ) : Prop where
  bands : ∀ i j, i ≤ j → j < q.N → q.band i ≤ q.band j
  starts : ∀ i j, i ≤ j → j < q.N → q.band i = q.band j → q.lo i ≤ q.lo j
  depth : ∀ b t, (q.active b t).card ≤ D * B

structure Events (C : Type*) where
  time : C → ℕ
  a : C → ℕ
  b : C → ℕ
  c : C → ℕ

structure Realizes (e : Events C) (g : PoleTable C P T) (S : Finset C) : Prop where
  first : ∀ x ∈ S, e.a x ∈ q.active (q.band (e.a x)) (e.time x)
  second : ∀ x ∈ S, e.b x ∈ q.active (q.band (e.a x)) (e.time x)
  third : ∀ x ∈ S, e.c x ∈ q.active (q.band (e.a x)) (e.time x)
  readA : ∀ x ∈ S, q.ticket (e.a x) = (g.a x).1
  readB : ∀ x ∈ S, q.ticket (e.b x) = (g.b x).1
  readC : ∀ x ∈ S, q.ticket (e.c x) = (g.c x).1

end Timeline
end
end OrchardAudit86.GP
