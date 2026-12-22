import Orchard.SweepUpper
import Orchard.NineteenResult
import Mathlib.Data.Nat.Find

/-!
# The least continuous threshold

Existence and finite bounds are separate from computing the exact
value. At its predecessor a real configuration exceeds the formula.
-/

noncomputable section
open scoped Classical

namespace Orchard

def ContinuousFrom (N : ℕ) : Prop := ∀ n, N ≤ n → Maximum n

theorem continuous_exists : ∃ N, ContinuousFrom N :=
  ⟨95496492, maximum_from_95496492⟩

def leastThreshold : ℕ := Nat.find continuous_exists

theorem least_spec : ContinuousFrom leastThreshold :=
  Nat.find_spec continuous_exists

theorem least_le {N : ℕ} (h : ContinuousFrom N) : leastThreshold ≤ N :=
  Nat.find_min' continuous_exists h

theorem continuous_iff (N : ℕ) : ContinuousFrom N ↔ leastThreshold ≤ N :=
  ⟨least_le,fun h n hn => least_spec n (h.trans hn)⟩

theorem least_bounds : 20 ≤ leastThreshold ∧ leastThreshold ≤ 95496492 :=
  ⟨Nineteen.threshold_lower least_spec,least_le maximum_from_95496492⟩

theorem last_exception : ¬ Maximum (leastThreshold - 1) := by
  intro h
  have h₀ := least_bounds.1
  have he : ContinuousFrom (leastThreshold - 1) := by
    intro n hn
    rcases hn.eq_or_lt with h'|h'
    · exact h' ▸ h
    exact least_spec n (by omega)
  have := least_le he
  omega

theorem last_witness : ∃ S : Finset Point, S.card = leastThreshold - 1 ∧ Violates S := by
  have h₀ := least_bounds.1
  by_contra! h
  apply last_exception
  apply (maximum_iff_upper _ (by omega)).mpr
  intro S hS
  rw [← hS]
  exact le_of_not_gt (h S hS)

theorem threshold_eq_iff {N : ℕ} (hn : 0 < N) :
    leastThreshold = N ↔ ContinuousFrom N ∧ ¬ Maximum (N-1) := by
  constructor
  · rintro rfl
    exact ⟨least_spec,last_exception⟩
  rintro ⟨h,he⟩
  have := least_le h
  by_contra hne
  exact he (least_spec _ (by omega))

end Orchard

#print axioms Orchard.continuous_exists
#print axioms Orchard.least_spec
#print axioms Orchard.continuous_iff
#print axioms Orchard.least_bounds
#print axioms Orchard.last_witness
#print axioms Orchard.threshold_eq_iff
