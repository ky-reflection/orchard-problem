import Orchard.DualSweep
import Orchard.SweepRun
import Orchard.Lower

/-!
# An unconditional continuous bound for the real orchard problem

A real sweep on each dual support supplies all the runs. Only the
number of failed chamber incidences is used here. No classification
or numerical input is assumed of the real set.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard
open Orchard.Dual

theorem Violates.spans {S : Finset Point} (h : Violates S) (hn : 4 ≤ S.card) :
    Spans S :=
  spans_of_triple hn (lt_of_le_of_lt (Nat.zero_le _) h)

theorem sweep_upper {S : Finset Point} {D : ℤ} (hD : 0 ≤ D)
    (hn : 3*((8*D+10)*(8*D+10)) ≤ (S.card : ℤ))
    (hs : Spans S) (hc : (cost S 3 : ℤ) ≤ D * (S.card : ℤ)) :
    triples S ≤ formula S.card := by
  apply RealRows.upper_of_runs (B := errors S 3) hD hn
  · rwa [← Nat.cast_sum,count_errors]
  intro p hp
  obtain ⟨w⟩ := sweep_exists hp
  exact w.strips hs hp

theorem upper_from_95496492 (n : ℕ) (hn : 95496492 ≤ n) : Upper n := by
  intro S hS
  subst n
  by_contra he
  have hv : Violates S := not_le.mp he
  have hs := hv.spans (by omega)
  have hc := cost_three hs
  have hb := hv.budget
  exact he (sweep_upper (D := 704) (by decide) (by omega) hs (by omega))

theorem maximum_from_95496492 (n : ℕ) (hn : 95496492 ≤ n) : Maximum n :=
  (maximum_iff_upper n (by omega)).mpr (upper_from_95496492 n hn)

end Orchard

#print axioms Orchard.sweep_upper
#print axioms Orchard.upper_from_95496492
#print axioms Orchard.maximum_from_95496492
