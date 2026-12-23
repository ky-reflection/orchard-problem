import research.translation.TriangleGeometry
import research.translation.TriangleCharge

/-!
# Non-Concurrent Weighted-Triangle Loss & Concurrent Pruning

Combines the geometric pair-ticket decomposition (`TriangleGeometry`) with the
pure finite weighted-triangle Cauchy–Schwarz bridge (`TriangleCharge`) to bound
non-concurrent pair loss by `t ^ 2 * mass ^ 2 ≤ 1000 * defects S ^ 3` and
restrict any coordinated triple system to concurrent triples carrying `Live`,
`active`, and `reach` witnesses.
-/

noncomputable section
open scoped Classical
open Finset

namespace Orchard.RealRows.TheoremC.Pencil

variable {S : Finset Point} {M : Finset Homogeneous} {G : Homogeneous → Rechart}
variable {t : ℕ} {T : Triples}

/-- **Non-Concurrent Pair Loss Bound (parameterized length `t + 3`)**:
For `t ≥ 3`, `m : joints S M`, and any triple system `T` whose triples satisfy
`CoordinatedAt S (t + 3)`, the ordered pairs belonging to non-concurrent triples
satisfy `t ^ 2 * Grid.mass S S (NonConcPair S M T) ^ 2 ≤ 1000 * defects S ^ 3`. -/
theorem nonconcurrent_mass_bound_at (m : joints S M) (ht : 3 ≤ t)
    (co : ∀ x y z, T x y z → CoordinatedAt S (t + 3) x y z) :
    t ^ 2 * Grid.mass S S (NonConcPair S M T) ^ 2 ≤ 1000 * defects S ^ 3 := by
  obtain ⟨lbl, third, hmem, hinj⟩ := nonConcPair_exists_label_at m ht co
  have h := Grid.pair_map_triangle_bound_of_sq_sum M
    ((S ×ˢ S).filter fun p => NonConcPair S M T p.1 p.2)
    (pairPool S) lbl third hmem hinj (pairPool_sq_sum M S)
  rw [nonConcPair_card_eq_mass] at h
  simpa only [show (10 : ℕ) ^ 3 = 1000 by decide] using h

/-- `Coordinated` wrapper for `nonconcurrent_mass_bound_at`. -/
theorem nonconcurrent_mass_bound (m : joints S M) (ht : 3 ≤ t)
    (long : ∀ d, Long S d → t + 3 ≤ d)
    (co : ∀ x y z, T x y z → Coordinated S x y z) :
    t ^ 2 * Grid.mass S S (NonConcPair S M T) ^ 2 ≤ 1000 * defects S ^ 3 :=
  nonconcurrent_mass_bound_at m ht fun _ _ _ hT => coordinatedAt_of_coordinated (co _ _ _ hT) long

/-- **Concurrent Pruning Theorem (parameterized length `t + 3`)**:
Restricting `T` to `ConcTriples S M T` preserves `linearTriple`, increases
`uncovered` by at most `Grid.mass S S (NonConcPair S M T)` with
`t ^ 2 * mass ^ 2 ≤ 1000 * defects S ^ 3`, and certifies that every surviving
triple `(x, y, z)` concurs at some `O ∈ M` with full cyclic `Live`, `active`,
and `reach` witnesses. -/
theorem concurrent_pruning_at (m : joints S M) (g : ∀ O ∈ M, Pole S O (G O))
    (ht : 3 ≤ t) (h : linearTriple S T)
    (co : ∀ x y z, T x y z → CoordinatedAt S (t + 3) x y z) :
    linearTriple S (ConcTriples S M T) ∧
    uncovered S (ConcTriples S M T) ≤ uncovered S T + Grid.mass S S (NonConcPair S M T) ∧
    t ^ 2 * Grid.mass S S (NonConcPair S M T) ^ 2 ≤ 1000 * defects S ^ 3 ∧
    ∀ x y z, ConcTriples S M T x y z →
      ∃ O ∈ M, ConcurrentAt S x y z O ∧
        Live S t (G O) x y z ∧ Live S t (G O) y z x ∧ Live S t (G O) z x y ∧
        x ∈ active S t (G O) ∧ y ∈ active S t (G O) ∧ z ∈ active S t (G O) ∧
        x ∈ reach S t O ∧ y ∈ reach S t O ∧ z ∈ reach S t O := by
  refine ⟨concurrent_linear h, concurrent_uncovered S T,
    nonconcurrent_mass_bound_at m ht co, ?_⟩
  rintro x y z ⟨hT, O, hO, hconc⟩
  obtain ⟨l1, l2, l3, rx, ry, rz⟩ := hconc.live_at (co x y z hT) (g O hO)
  exact ⟨O, hO, hconc, l1, l2, l3, l3.mem, l1.mem, l2.mem, rx, ry, rz⟩

/-- `Coordinated` wrapper for `concurrent_pruning_at`. -/
theorem concurrent_pruning (m : joints S M) (g : ∀ O ∈ M, Pole S O (G O))
    (ht : 3 ≤ t) (long : ∀ d, Long S d → t + 3 ≤ d) (h : linearTriple S T)
    (co : ∀ x y z, T x y z → Coordinated S x y z) :
    linearTriple S (ConcTriples S M T) ∧
    uncovered S (ConcTriples S M T) ≤ uncovered S T + Grid.mass S S (NonConcPair S M T) ∧
    t ^ 2 * Grid.mass S S (NonConcPair S M T) ^ 2 ≤ 1000 * defects S ^ 3 ∧
    ∀ x y z, ConcTriples S M T x y z →
      ∃ O ∈ M, ConcurrentAt S x y z O ∧
        Live S t (G O) x y z ∧ Live S t (G O) y z x ∧ Live S t (G O) z x y ∧
        x ∈ active S t (G O) ∧ y ∈ active S t (G O) ∧ z ∈ active S t (G O) ∧
        x ∈ reach S t O ∧ y ∈ reach S t O ∧ z ∈ reach S t O :=
  concurrent_pruning_at m g ht h fun _ _ _ hT => coordinatedAt_of_coordinated (co _ _ _ hT) long

#print axioms nonconcurrent_mass_bound_at
#print axioms nonconcurrent_mass_bound
#print axioms concurrent_pruning_at
#print axioms concurrent_pruning

end Orchard.RealRows.TheoremC.Pencil
