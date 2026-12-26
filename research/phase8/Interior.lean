import Orchard.StripRun

/-! A rich line meeting every central pair cannot switch columns. -/
namespace Orchard.RealRows.Phase8

theorem column_constant {d : Run} {S : Finset Point} {p : Point} {l : Set Point}
    (h : d.Valid S p) (hl : IsLine l) (hr : 4 ≤ (pointsOn S l).card)
    (hit : ∀ i, i < d.m → d.q i ∈ l ∨ d.r i ∈ l) :
    ∀ i, i < d.m → (d.q i ∈ l ↔ d.q 0 ∈ l) := by
  intro i
  induction i with
  | zero => exact fun _ => Iff.rfl
  | succ i ih =>
    intro hi
    have hi' : i < d.m := by omega
    refine Iff.trans ?_ (ih hi')
    constructor
    · intro hq
      exact (hit i hi').resolve_right
        ((h.plus i hi).swap.swap_last.avoids hl hr hq)
    · intro hq
      exact (hit (i+1) hi).resolve_right
        ((h.minus i hi).swap_last.swap.swap_last.avoids hl hr hq)

#print axioms column_constant
end Orchard.RealRows.Phase8
