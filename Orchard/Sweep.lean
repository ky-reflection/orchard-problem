import Orchard.DualSides

/-!
# Sweep data for one real dual support

The directions are in linear order after opening the projective line
at a point away from the configuration. A gap carries the chamber on
the positive side of the pivot. Its two endpoints are represented by
weak sign vectors. The step at a vertex flips precisely its tests other
than the pivot, irrespective of the multiplicity.
-/

noncomputable section
open scoped Classical

namespace Orchard.Dual

structure Sweep (S : Finset Point) (p : Point) where
  m : ℕ
  L : ℕ → Set Point
  A : ℕ → Finset Point
  distinct : ∀ i j, i < m → j < m → i ≠ j → L i ≠ L j
  line : ∀ i, i < m → L i ∈ lines S ∧ p ∈ L i
  cover : ∀ q ∈ S.erase p, ∃ i, i < m ∧ Orchard.line p q = L i
  wall : ∀ i, i+1 < m → A i ∈ chambers S ∧ p ∈ sides S (A i)
  inj : ∀ i j, i+1 < m → j+1 < m → A i = A j → i = j
  left : ∀ i, i+1 < m → ∃ x, Weak S (A i) x ∧ ∀ t : Point, val t x = 0 ↔ t ∈ L i
  right : ∀ i, i+1 < m → ∃ x, Weak S (A i) x ∧ ∀ t : Point, val t x = 0 ↔ t ∈ L (i+1)
  step : ∀ i, i+2 < m → ∀ t ∈ S, t ≠ p →
    (t ∈ A (i+1) ↔ if t ∈ L (i+1) then t ∉ A i else t ∈ A i)
  fixed : ∀ i, i+1 < m → p ∈ A i

end Orchard.Dual
